-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_child_checkpoint_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T10:47:45.095823+00:00
-- url     : https://prove2.me/submissions/d9d8bf51-b67b-405f-ab9a-62ed083c2dd5

import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

private theorem childCheckpointImported_interaction_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j),
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem childCheckpointImported_interaction_after_inactive : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true),
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem logCapacity_mono {n m : ℕ} (hn : n ≤ m) : logCapacity n ≤ logCapacity m := by
  unfold logCapacity
  have hN : 0 < ((max 2 n : ℕ) : ℝ) := by exact_mod_cast (show 0 < max 2 n by omega)
  have hM : ((max 2 n : ℕ) : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by
    exact_mod_cast max_le_max_left 2 hn
  exact add_le_add_right (Real.log_le_log hN hM) 1

private theorem scheduler_logCapacity_nonneg (m : ℕ) : 0 ≤ logCapacity m := by
  have hBase : 1 ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  exact add_nonneg (by norm_num) (Real.log_nonneg hBase)

private theorem reweightedSubgraph_length_le {n : ℕ} {G H : Graph}
    (h : ReweightedSubgraph n G H) : H.length ≤ G.length := by
  classical
  have hids : (H.map Edge.id).toFinset ⊆ (G.map Edge.id).toFinset := by
    intro id hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨_,_,_,_,f,hf,hid,_⟩ := h.2 e he
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨f,hf,hid.symm⟩
  simpa only [List.toFinset_card_of_nodup h.1, List.length_map] using
    (Finset.card_le_card hids).trans (List.toFinset_card_le (G.map Edge.id))

private theorem successful_child_prefix {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (hs : Successful P B n globalM 0 T η G true S accuracy ω) :
    ∃ (first : Snapshot), (first.work : ℝ) ≤ initBudget B n globalM η ∧
      ∀ (i j : ℕ) (o : Snapshot),
        (interaction P n globalM 0 T η G true S ω i).outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧
        accuracy o.G o.H ∧
        (o.H.length : ℝ) ≤ sizeBudget B n globalM η ∧
        (o.work : ℝ) - first.work ≤ updateBudget B globalM j η := by
  obtain ⟨k, done, first, _, _, hFirst, hFrames⟩ := hs
  refine ⟨first, hFirst, ?_⟩
  intro i j o ho
  rcases le_total i k with hi | hi
  swap
  · rw [childCheckpointImported_interaction_after_inactive P n globalM 0 T η G true S ω hi (Or.inl done)] at ho
    exact hFrames j o ho
  have hPrefix := childCheckpointImported_interaction_outputs_prefix P n globalM 0 T η G true S ω hi
  have hIndex : j < (interaction P n globalM 0 T η G true S ω i).outputs.length :=
    (List.getElem?_eq_some_iff.mp ho).1
  apply hFrames j o
  rw [List.prefix_iff_getElem?.mp hPrefix j hIndex, ← List.getElem?_eq_getElem hIndex]
  exact ho

/-- The update allowance is measured from the first output of the same
virtual execution, even when the parent publishes the child much later. -/
private theorem successful_child_work_from_birth {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (success : Successful P B n m 0 T η G true S accuracy ω)
    {birthTick tick index : ℕ} {birth current : Snapshot}
    (birthSeen : (interaction P n m 0 T η G true S ω birthTick).outputs[0]? = some birth)
    (currentSeen : (interaction P n m 0 T η G true S ω tick).outputs[index]? = some current) :
    (birth.work : ℝ) ≤ initBudget B n m η ∧
      (current.work : ℝ)-birth.work ≤ updateBudget B m index η := by
  obtain ⟨finish,done,first,rest,outputs,firstBound,all⟩ := success
  have atFinish {time i : ℕ} {o : Snapshot}
      (seen : (interaction P n m 0 T η G true S ω time).outputs[i]? = some o) :
      (interaction P n m 0 T η G true S ω finish).outputs[i]? = some o := by
    rcases le_total time finish with early | late
    · have covered := childCheckpointImported_interaction_outputs_prefix P n m 0 T η G true S ω early
      have inside := (List.getElem?_eq_some_iff.mp seen).1
      rw [List.prefix_iff_getElem?.mp covered i inside,← List.getElem?_eq_getElem inside]
      exact seen
    · rwa [childCheckpointImported_interaction_after_inactive P n m 0 T η G true S ω late (Or.inl done)] at seen
  have firstActual := atFinish birthSeen
  rw [outputs] at firstActual
  have origin : first = birth := by simpa using firstActual
  exact ⟨origin ▸ firstBound,origin ▸ (all index current (atFinish currentSeen)).2.2.2⟩

/-- The stronger initialization guarantee still implies the ordinary
capacity-based success predicate used by Theorem 4.1. -/
private theorem additiveChildSuccess_to_successful {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hB : PositiveBounds B) (hη : 0 < η) (hCap : G.length ≤ globalM)
    (hs : AdditiveChildSuccess P B n globalM T η G S ω) :
    Successful P B n globalM 0 T η G true S
      (fun G' H => opNorm (laplacian n H - laplacian n G') ≤ η * initialMaxDegree n G) ω := by
  have hLog : 0 ≤ logCapacity globalM := by
    have hMax : 1 ≤ ((max 2 globalM : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ max 2 globalM by omega)
    exact add_nonneg (by norm_num) (Real.log_nonneg hMax)
  have hCapReal : (G.length : ℝ) ≤ globalM := by exact_mod_cast hCap
  have hInit : localAdditiveInitBudget B n globalM η G ≤ initBudget B n globalM η := by
    unfold localAdditiveInitBudget initBudget
    have hSize : (n : ℝ) + G.length + 1 ≤ n + globalM + 1 := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize hB.2.1.le) (pow_nonneg hLog _))
      (pow_nonneg (inv_nonneg.mpr hη.le) _)
  obtain ⟨k, hDone, first, rest, hOut, hFirst, hFrames⟩ := hs
  exact ⟨k, hDone, first, rest, hOut, hFirst.trans hInit, hFrames⟩

private theorem localAdditiveInitBudget_lt_capacity_budget {B : ResourceBounds}
    {n globalM : ℕ} {η : ℝ} {G : Graph}
    (hB : PositiveBounds B) (hη : 0 < η) (hCap : G.length < globalM) :
    localAdditiveInitBudget B n globalM η G < initBudget B n globalM η := by
  have hBase : 1 ≤ ((max 2 globalM : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ max 2 globalM by omega)
  have hLog : 0 < logCapacity globalM := by
    unfold logCapacity
    have h := Real.log_nonneg hBase
    linarith
  have hLength : (G.length : ℝ) < globalM := by exact_mod_cast hCap
  have hSize : (n : ℝ) + G.length + 1 < n + globalM + 1 := by linarith
  unfold localAdditiveInitBudget initBudget
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hSize hB.2.1) (pow_pos hLog _))
    (pow_pos (inv_pos.mpr hη) _)

private theorem additive_child_at_birth_capacity (P : OnlineProgram) (B : ResourceBounds)
    (n m T d : ℕ) (η c : ℝ) (G : Graph) (S : Strategy) (hc : 0 ≤ c)
    (scale : max 2 m ≤ (max 2 G.length)^d)
    (child : successLowerBound G.length ((d : ℝ)*c) ≤ continuousTapeLaw
      {ω | Successful P B n G.length 0 T η G true S
        (fun live H => opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G) ω}) :
    successLowerBound m c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess P B n G.length T η G S ω} := by
  apply le_trans _ child
  apply ENNReal.ofReal_le_ofReal
  apply sub_le_sub_left
  change ((max 2 G.length : ℕ) : ℝ)^(-((d : ℝ)*c)) ≤ ((max 2 m : ℕ) : ℝ)^(-c)
  have bound : ((max 2 m : ℕ) : ℝ) ≤ ((max 2 G.length : ℕ) : ℝ)^d := by exact_mod_cast scale
  rw [show -((d : ℝ)*c) = (d : ℝ)*(-c) by ring,
    Real.rpow_mul (Nat.cast_nonneg _) _ _,Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (show 0 < max 2 m by omega)) bound (neg_nonpos.mpr hc)

private theorem ChildCheckpoint.guarantees {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hB : PositiveBounds B) (hη : 0 ≤ η) :
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤ η*initialMaxDegree p.parent.length p.birth ∧
    (H.length : ℝ) ≤ B.sizeConstant*logCapacity m^B.sizeLogExponent*η⁻¹^B.sizeAccuracyExponent*p.parent.length := by
  obtain ⟨first,_,allFrames⟩ := successful_child_prefix v.success
  obtain ⟨ticks,j,w,seen⟩ := v.visible
  obtain ⟨sub,approx,size,_⟩ := allFrames ticks j _ seen
  refine ⟨sub,approx,size.trans ?_⟩
  unfold sizeBudget
  calc
    _ ≤ B.sizeConstant * p.parent.length * logCapacity m ^ B.sizeLogExponent *
        η⁻¹ ^ B.sizeAccuracyExponent := by
      gcongr
      · exact mul_nonneg hB.1.le (Nat.cast_nonneg _)
      · exact scheduler_logCapacity_nonneg _
      · exact logCapacity_mono v.capacity_le
    _ = _ := by ring

/-- Use the budget at the child's own capacity before applying the
uniform bound in terms of the parent capacity. -/
private theorem ChildCheckpoint.guarantees_of_size {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η A : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hSize : sizeBudget B p.parent.length v.capacity η ≤ A*p.parent.length) :
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      η*initialMaxDegree p.parent.length p.birth ∧
      (H.length : ℝ) ≤ A*p.parent.length := by
  obtain ⟨first,_,allFrames⟩ := successful_child_prefix v.success
  obtain ⟨ticks,j,w,seen⟩ := v.visible
  obtain ⟨sub,approx,size,_⟩ := allFrames ticks j _ seen
  exact ⟨sub,approx,size.trans hSize⟩

private theorem ChildCheckpoint.output_count_le_birth {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (decremental : p.live.Sublist p.birth) :
    H.length ≤ p.birth.length := by
  obtain ⟨_,_,allFrames⟩ := successful_child_prefix v.success
  obtain ⟨ticks,j,w,seen⟩ := v.visible
  have reweighted := (allFrames ticks j _ seen).1
  exact (reweightedSubgraph_length_le reweighted).trans decremental.length_le

open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

open private encodeInitialSampler from Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints

private theorem childCheckpointImported_edit_records : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem checkpoint_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

private theorem childCheckpoint_key (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  checkpoint_fold_key batch.erasedRev batch.start

private theorem PieceBatch.initialSampler_matches (b : PieceBatch) (live : b.checkpoint.live.Sublist b.checkpoint.birth) :
    SamplerMatchesPiece b b.initialSampler := by
  exact ⟨childCheckpoint_key b,rfl,rfl,live⟩

private theorem SamplerMatchesPiece.erase {p q : PieceBatch} (h : SamplerMatchesPiece p q) (id : ℕ) :
    SamplerMatchesPiece {p with erasedRev := id::p.erasedRev} {q with erasedRev := id::q.erasedRev} := by
  refine ⟨h.key,h.parent,?_,h.birth⟩
  change (q.checkpoint.live.filter fun e => e.id != id) = (p.checkpoint.live.filter fun e => e.id != id)
  rw [h.live]

private theorem SamplerMatchesPiece.advance {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edit : PieceEdit) :
    List.Forall₂ SamplerMatchesPiece (advancePieceBatches pieces edit) (advancePieceBatches samplers edit) := by
  cases edit with
  | create key parent edges =>
    exact .cons ⟨rfl,rfl,rfl,List.Sublist.refl _⟩ matched
  | eraseEdge key id =>
    induction matched with
    | nil => exact .nil
    | @cons a b as bs h rel ih =>
      by_cases selected : a.start.key = key
      · simp only [advancePieceBatches,List.map_cons,h.key,if_pos selected]
        exact .cons (h.erase id) ih
      · simp only [advancePieceBatches,List.map_cons,h.key,if_neg selected]
        exact .cons h ih
  | remove key =>
    induction matched with
    | nil => exact .nil
    | @cons a b as bs h rel ih =>
      by_cases selected : a.start.key = key
      · simpa [advancePieceBatches,h.key,selected] using ih
      · simp only [advancePieceBatches,List.filter_cons,h.key,show (a.start.key != key) = true by simp [selected],if_true]
        exact .cons h ih

private theorem initialSamplerEdits_fold (batches : List PieceBatch) :
    (initialSamplerEdits batches).foldl advancePieceBatches [] = batches.map PieceBatch.initialSampler := by
  induction batches with
  | nil => rfl
  | cons b rest ih =>
    simp [initialSamplerEdits,List.reverse_cons,List.map_append,List.foldl_append,initialSamplerEdits] at ih ⊢
    rw [ih]
    simp only [advancePieceBatches,PieceBatch.initialSampler,childCheckpoint_key]

private theorem initialSamplerEdits_onlyBirths (batches : List PieceBatch) :
    ∀ edit ∈ initialSamplerEdits batches, edit.isBirth := by
  intro edit member
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp member
  trivial

private theorem decodeEdits_initialPacket (tag dimensions : Edge) (parents edges rest : Graph) (fuel : ℕ)
    (birth : tag.id = 2) (parentCount : dimensions.id = parents.length) (edgeCount : dimensions.u = edges.length) :
    decodeEdits (fuel+1) (tag::dimensions::(parents++(edges++rest))) =
      (decodeEdits fuel rest).map (PieceEdit.create tag.u (parents.map Edge.id)
        (edges.map fun e => {e with weight := 1}) :: ·) := by
  have fits : parents.length+edges.length ≤ (parents++(edges++rest)).length := by simp
  have tail : (parents++(edges++rest)).drop (parents.length+edges.length) = rest := by
    rw [← List.drop_drop,List.drop_left,List.drop_left]
  simp only [decodeEdits,birth,parentCount,edgeCount,if_pos fits,List.take_left,List.drop_left,tail]

private theorem encodeInitialSampler_decode (b : PieceBatch) (rows : Graph) (fuel : ℕ)
    (unit : UnweightedInput b.checkpoint.live) :
    decodeEdits (fuel+1) (encodeInitialSampler b ++ rows) =
      (decodeEdits fuel rows).map
        (PieceEdit.create b.checkpoint.key b.checkpoint.parent b.checkpoint.live :: ·) := by
  let p := b.checkpoint
  let labels : Graph := p.parent.map (fun v => ⟨v,0,0,1⟩)
  have labelLength : labels.length = p.parent.length := List.length_map _
  have labelsAt : labels.map Edge.id = p.parent := by simp [labels,List.map_map,Function.comp_def]
  have liveAt : p.live.map (fun e => {e with weight := 1}) = p.live := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id p.live)
    intro e member
    cases e
    simp [← unit _ member]
  simpa only [encodeInitialSampler,List.cons_append,List.append_assoc,labelsAt,liveAt] using
    decodeEdits_initialPacket ⟨2,p.key,0,1⟩ ⟨p.parent.length,p.live.length,0,1⟩ labels p.live rows fuel
      rfl labelLength.symm rfl

private theorem initialSamplerReport_decodes (batches : List PieceBatch)
    (unit : ∀ b ∈ batches, UnweightedInput b.checkpoint.live) :
    decodeEdits (initialSamplerReport batches).length (initialSamplerReport batches) =
      some (initialSamplerEdits batches) := by
  have ordered (xs : List PieceBatch) (fuel : ℕ) (more : xs.length ≤ fuel)
      (valid : ∀ b ∈ xs, UnweightedInput b.checkpoint.live) :
      decodeEdits fuel (xs.flatMap encodeInitialSampler) =
        some (xs.map fun b => .create b.checkpoint.key b.checkpoint.parent b.checkpoint.live) := by
    induction xs generalizing fuel with
    | nil => cases fuel <;> rfl
    | cons b tail ih =>
      cases fuel with
      | zero => simp at more
      | succ fuel =>
        simp only [List.flatMap_cons,List.map_cons]
        rw [encodeInitialSampler_decode _ _ _ (valid b (by simp))]
        rw [ih _ (by simpa using more) (fun a ha => valid a (List.mem_cons_of_mem _ ha))]
        rfl
  have space (xs : List PieceBatch) : xs.length ≤ (xs.flatMap encodeInitialSampler).length := by
    induction xs with
    | nil => exact le_rfl
    | cons b tail ih =>
      simp only [List.flatMap_cons,List.length_cons,List.length_append,encodeInitialSampler] at *
      omega
  exact ordered batches.reverse _ (space _) (fun b hb => unit b (by simpa using hb))

private theorem initialSamplerReport_length (batches : List PieceBatch)
    (unit : ∀ b ∈ batches, UnweightedInput b.checkpoint.live) :
    (initialSamplerReport batches).length = frameRecordCount (initialSamplerEdits batches) :=
  (childCheckpointImported_edit_records (initialSamplerReport_decodes batches unit)).symm

private theorem initialSamplerEdits_valid_birth {C φ : ℝ} {n m : ℕ} {G : Graph} {pieces : List PieceBatch}
    (valid : ValidDecomposition C φ n m G (pieces.map PieceBatch.checkpoint))
    {key : ℕ} {labels : List ℕ} {edges : Graph}
    (birth : PieceEdit.create key labels edges ∈ initialSamplerEdits pieces) :
    ValidGraph labels.length edges ∧ UnweightedInput edges := by
  obtain ⟨piece,member,eq⟩ := List.mem_map.mp birth
  obtain ⟨rfl,rfl,rfl⟩ := PieceEdit.create.inj eq
  have properties := valid.2.2.2.2 piece.checkpoint (List.mem_map_of_mem (List.mem_reverse.mp member))
  exact ⟨properties.2.2.2.1,properties.2.2.2.2.2.1⟩

/-- The rebased report fits within the original frame's record budget. -/
private theorem initialSamplerEdits_records (edits : List PieceEdit) :
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches [])) ≤ frameRecordCount edits := by
  let words (b : PieceBatch) := 2+b.checkpoint.parent.length+b.checkpoint.live.length
  let size (batches : List PieceBatch) := (batches.map words).sum
  have eraseSize (b : PieceBatch) (id : ℕ) : words {b with erasedRev := id::b.erasedRev} ≤ words b := by
    change 2+b.checkpoint.parent.length+(b.checkpoint.live.filter fun e => e.id != id).length ≤ words b
    exact Nat.add_le_add_left (List.length_filter_le _ _) _
  have subset (memo : List PieceBatch) (key : ℕ) : size (advancePieceBatches memo (.remove key)) ≤ size memo := by
    induction memo with
    | nil => simp [size,advancePieceBatches]
    | cons b tail ih =>
      by_cases hit : b.start.key = key
      · have h : size (advancePieceBatches tail (.remove key)) ≤ size tail := ih
        simpa [advancePieceBatches,size,hit] using h.trans (Nat.le_add_left (size tail) (words b))
      · simpa [advancePieceBatches,size,hit] using Nat.add_le_add_left ih (words b)
  have shrinks (memo : List PieceBatch) (key id : ℕ) : size (advancePieceBatches memo (.eraseEdge key id)) ≤ size memo := by
    induction memo with
    | nil => simp [size,advancePieceBatches]
    | cons b tail ih =>
      by_cases hit : b.start.key = key
      · simpa [advancePieceBatches,size,hit] using Nat.add_le_add (eraseSize b id) ih
      · simpa [advancePieceBatches,size,hit] using Nat.add_le_add_left ih (words b)
  have one (memo : List PieceBatch) (edit : PieceEdit) : size (advancePieceBatches memo edit) ≤ size memo+pieceEditRecords edit := by
    cases edit with
    | remove key => exact (subset memo key).trans (Nat.le_add_right _ _)
    | eraseEdge key id => exact (shrinks memo key id).trans (Nat.le_add_right _ _)
    | create key parents edges => simp [size,words,advancePieceBatches,initialPieceBatch,newPiece,PieceBatch.checkpoint,pieceEditRecords]; omega
  have all (records : List PieceEdit) (memo : List PieceBatch) :
      size (records.foldl advancePieceBatches memo) ≤ size memo+frameRecordCount records := by
    induction records generalizing memo with
    | nil => simp [frameRecordCount]
    | cons edit rest ih =>
      have charge := one memo edit
      have accumulated := ih (advancePieceBatches memo edit)
      simp only [List.foldl_cons,frameRecordCount,List.map_cons,List.sum_cons] at accumulated ⊢
      omega
  have emitted (memo : List PieceBatch) : frameRecordCount (initialSamplerEdits memo) = size memo := by
    simp only [frameRecordCount,initialSamplerEdits,List.map_map,Function.comp_def,pieceEditRecords,List.map_reverse,List.sum_reverse,size,words]
  rw [emitted]
  simpa [size] using all edits []

private theorem SamplerMatchesPiece.fold_advance {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edits : List PieceEdit) :
    List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces)
      (edits.foldl advancePieceBatches samplers) := by
  induction edits generalizing pieces samplers with
  | nil => exact matched
  | cons edit rest ih => exact ih (SamplerMatchesPiece.advance matched edit)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (hs : Successful P B n globalM 0 T η G true S accuracy ω),
    ∃ (first : Snapshot), (first.work : ℝ) ≤ initBudget B n globalM η ∧
      ∀ (i j : ℕ) (o : Snapshot),
        (interaction P n globalM 0 T η G true S ω i).outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧
        accuracy o.G o.H ∧
        (o.H.length : ℝ) ≤ sizeBudget B n globalM η ∧
        (o.work : ℝ) - first.work ≤ updateBudget B globalM j η) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (success : Successful P B n m 0 T η G true S accuracy ω)
    {birthTick tick index : ℕ} {birth current : Snapshot}
    (birthSeen : (interaction P n m 0 T η G true S ω birthTick).outputs[0]? = some birth)
    (currentSeen : (interaction P n m 0 T η G true S ω tick).outputs[index]? = some current),
    (birth.work : ℝ) ≤ initBudget B n m η ∧
      (current.work : ℝ)-birth.work ≤ updateBudget B m index η) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hB : PositiveBounds B) (hη : 0 < η) (hCap : G.length ≤ globalM)
    (hs : AdditiveChildSuccess P B n globalM T η G S ω),
    Successful P B n globalM 0 T η G true S
      (fun G' H => opNorm (laplacian n H - laplacian n G') ≤ η * initialMaxDegree n G) ω) ∧
  (∀ {B : ResourceBounds}
    {n globalM : ℕ} {η : ℝ} {G : Graph}
    (hB : PositiveBounds B) (hη : 0 < η) (hCap : G.length < globalM),
    localAdditiveInitBudget B n globalM η G < initBudget B n globalM η) ∧
  (∀ (P : OnlineProgram) (B : ResourceBounds)
    (n m T d : ℕ) (η c : ℝ) (G : Graph) (S : Strategy) (hc : 0 ≤ c)
    (scale : max 2 m ≤ (max 2 G.length)^d)
    (child : successLowerBound G.length ((d : ℝ)*c) ≤ continuousTapeLaw
      {ω | Successful P B n G.length 0 T η G true S
        (fun live H => opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G) ω}),
    successLowerBound m c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess P B n G.length T η G S ω}) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hB : PositiveBounds B) (hη : 0 ≤ η),
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤ η*initialMaxDegree p.parent.length p.birth ∧
    (H.length : ℝ) ≤ B.sizeConstant*logCapacity m^B.sizeLogExponent*η⁻¹^B.sizeAccuracyExponent*p.parent.length) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η A : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hSize : sizeBudget B p.parent.length v.capacity η ≤ A*p.parent.length),
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      η*initialMaxDegree p.parent.length p.birth ∧
      (H.length : ℝ) ≤ A*p.parent.length) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (decremental : p.live.Sublist p.birth),
    H.length ≤ p.birth.length) ∧
  (∀ (b : PieceBatch) (live : b.checkpoint.live.Sublist b.checkpoint.birth),
    SamplerMatchesPiece b b.initialSampler) ∧
  (∀ {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edit : PieceEdit),
    List.Forall₂ SamplerMatchesPiece (advancePieceBatches pieces edit) (advancePieceBatches samplers edit)) ∧
  (∀ (batches : List PieceBatch),
    (initialSamplerEdits batches).foldl advancePieceBatches [] = batches.map PieceBatch.initialSampler) ∧
  (∀ (batches : List PieceBatch),
    ∀ edit ∈ initialSamplerEdits batches, edit.isBirth) ∧
  (∀ (tag dimensions : Edge) (parents edges rest : Graph) (fuel : ℕ)
    (birth : tag.id = 2) (parentCount : dimensions.id = parents.length) (edgeCount : dimensions.u = edges.length),
    decodeEdits (fuel+1) (tag::dimensions::(parents++(edges++rest))) =
      (decodeEdits fuel rest).map (PieceEdit.create tag.u (parents.map Edge.id)
        (edges.map fun e => {e with weight := 1}) :: ·)) ∧
  (∀ (batches : List PieceBatch)
    (unit : ∀ b ∈ batches, UnweightedInput b.checkpoint.live),
    decodeEdits (initialSamplerReport batches).length (initialSamplerReport batches) =
      some (initialSamplerEdits batches)) ∧
  (∀ (batches : List PieceBatch)
    (unit : ∀ b ∈ batches, UnweightedInput b.checkpoint.live),
    (initialSamplerReport batches).length = frameRecordCount (initialSamplerEdits batches)) ∧
  (∀ {C φ : ℝ} {n m : ℕ} {G : Graph} {pieces : List PieceBatch}
    (valid : ValidDecomposition C φ n m G (pieces.map PieceBatch.checkpoint))
    {key : ℕ} {labels : List ℕ} {edges : Graph}
    (birth : PieceEdit.create key labels edges ∈ initialSamplerEdits pieces),
    ValidGraph labels.length edges ∧ UnweightedInput edges) ∧
  (∀ (edits : List PieceEdit),
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches [])) ≤ frameRecordCount edits) ∧
  (∀ {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edits : List PieceEdit),
    List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces)
      (edits.foldl advancePieceBatches samplers)) :=
  ⟨@successful_child_prefix,
    @successful_child_work_from_birth,
    @additiveChildSuccess_to_successful,
    @localAdditiveInitBudget_lt_capacity_budget,
    @additive_child_at_birth_capacity,
    @ChildCheckpoint.guarantees,
    @ChildCheckpoint.guarantees_of_size,
    @ChildCheckpoint.output_count_le_birth,
    @PieceBatch.initialSampler_matches,
    @SamplerMatchesPiece.advance,
    @initialSamplerEdits_fold,
    @initialSamplerEdits_onlyBirths,
    @decodeEdits_initialPacket,
    @initialSamplerReport_decodes,
    @initialSamplerReport_length,
    @initialSamplerEdits_valid_birth,
    @initialSamplerEdits_records,
    @SamplerMatchesPiece.fold_advance⟩

#print axioms solution
