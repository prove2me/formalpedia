-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sparse_step_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T00:45:14.272451+00:00
-- url     : https://prove2.me/submissions/fb666282-5e5e-4538-a5ff-6dda888e4617

import Definitions.hex_52.hex_58.Def_AdaptiveRefresh_Main_Reduction_SchedulerSparseSteps
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_99.hex_41.Thm_AdaptiveRefresh_Main_Reduction_packed_weighted_graph_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

private theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

private def inputEdgeField (n m : ℕ) (G : Graph) (i field : ℕ) : ℕ :=
  ((initialNatInput n m G)[exactOutputHead i + 2 + field]?).getD 0

private theorem edge_field_cells (G : Graph) (i : ℕ) :
    let cells := G.flatMap (fun e => [e.id, e.u, e.v])
    cells[3*i]? = G[i]?.map Edge.id ∧
      cells[3*i+1]? = G[i]?.map Edge.u ∧
      cells[3*i+2]? = G[i]?.map Edge.v := by
  induction G generalizing i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h0 : 3*(i+1) = (3*i).succ.succ.succ := by omega
      have h1 : 3*(i+1)+1 = (3*i+1).succ.succ.succ := by omega
      have h2 : 3*(i+1)+2 = (3*i+2).succ.succ.succ := by omega
      simpa [h0,h1,h2] using ih i

private theorem exactInputEdgeFields (n m : ℕ) (G : Graph) (i : Fin G.length) :
    inputEdgeField n m G i.val 0 = G[i].id ∧
    inputEdgeField n m G i.val 1 = G[i].u ∧
    inputEdgeField n m G i.val 2 = G[i].v := by
  obtain ⟨h0,h1,h2⟩ := edge_field_cells G i.val
  have ha₀ : exactOutputHead i.val + 2 + 0 = (3*i.val).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₁ : exactOutputHead i.val + 2 + 1 = (3*i.val+1).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₂ : exactOutputHead i.val + 2 + 2 = (3*i.val+2).succ.succ.succ := by simp [exactOutputHead_eq]
  simp [inputEdgeField, initialNatInput, ha₀, ha₁, ha₂, h0,h1,h2,
    List.getElem?_eq_getElem i.isLt]

private theorem weighted_input_fields (n m : ℕ) (ε : ℝ) (G : Graph) (i : Fin G.length) :
    let ns := initialNatInput n m G
    let rs := initialRealInput ε G
    ns[3*i.val+3]?.getD 0 = G[i].id ∧ ns[3*i.val+4]?.getD 0 = G[i].u ∧
    ns[3*i.val+5]?.getD 0 = G[i].v ∧ rs[i.val+1]?.getD 0 = G[i].weight := by
  obtain ⟨hid,hu,hv⟩ := exactInputEdgeFields n m G i
  simp only [inputEdgeField, exactOutputHead_eq] at hid hu hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, Nat.add_assoc] using hid
  · simpa only [Nat.add_assoc] using hu
  · simpa only [Nat.add_assoc] using hv
  · simp [initialRealInput]

private theorem exactDeleteMemory_count (nm : ℕ → ℕ) (base id : ℕ) :
    exactDeleteMemory nm base id 0 = nm 0 - 1 := by
  simp [exactDeleteMemory]

private theorem exactDeleteMemory_output_cells (nm : ℕ → ℕ) (base id j k field : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) (hk : k < nm 0 - 1) (hf : field < 3) :
    exactDeleteMemory nm base id (3*k + 1 + field) =
      nm (3 * (if k = j then nm 0 - 1 else k) + 1 + field) := by
  have hz : 3*k + 1 + field ≠ 0 := by omega
  have hsep (moved : ℕ) : 3*k + 1 + field ≠ base + moved := by omega
  have hd (moved : ℕ) : base + moved ≠ 3*k + 1 + field := (hsep moved).symm
  simp only [exactDeleteMemory, hpos, Nat.add_sub_cancel, exactOutputHead_eq,
    Function.update_apply, Ne.symm hz, if_false, hd]
  by_cases hkj : k = j
  · subst k
    have hfield : field = 0 ∨ field = 1 ∨ field = 2 := by omega
    rcases hfield with rfl | rfl | rfl <;> simp <;> omega
  · have h0 : 3*j + 1 ≠ 3*k + 1 + field := by omega
    have h1 : 3*j + 1 + 1 ≠ 3*k + 1 + field := by omega
    have h2 : 3*j + 1 + 1 + 1 ≠ 3*k + 1 + field := by omega
    simp [hkj, h0.symm, h1.symm, h2.symm, hsep]

private theorem exactDeleteMemory_dictionary (nm : ℕ → ℕ) (base id j query : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) :
    exactDeleteMemory nm base id (base + query) =
      if query = nm (3 * (nm 0 - 1) + 1) then j + 1 else nm (base + query) := by
  have h0 : 3*j + 1 ≠ base + query := by omega
  have h1 : 3*j + 1 + 1 ≠ base + query := by omega
  have h2 : 3*j + 1 + 1 + 1 ≠ base + query := by omega
  have hz : 0 ≠ base + query := by omega
  have hb : base ≠ 0 := by omega
  simp [exactDeleteMemory, hpos, exactOutputHead_eq, Function.update_apply, h0.symm, h1.symm,
    h2.symm, hz.symm, hb]

private theorem exactDeleteMemory_preserves_index (nm : ℕ → ℕ) (base id j : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1) (hj : j < nm 0)
    (hdict : ∀ i < nm 0, nm (base + nm (3 * i + 1)) = i + 1) :
    ∀ i < exactDeleteMemory nm base id 0,
      exactDeleteMemory nm base id (base + exactDeleteMemory nm base id (3 * i + 1)) = i + 1 := by
  intro i hi
  rw [exactDeleteMemory_count] at hi
  have hi' : i < nm 0 := by omega
  have hl : nm 0 - 1 < nm 0 := by omega
  have hcell := exactDeleteMemory_output_cells nm base id j i 0 hbase hpos hj hi (by decide)
  simp only [Nat.add_zero] at hcell
  rw [hcell, exactDeleteMemory_dictionary nm base id j _ hbase hpos hj]
  by_cases hij : i = j
  · simp [hij]
  · have hne : nm (3 * i + 1) ≠ nm (3 * (nm 0 - 1) + 1) := by
      intro heq
      have ha := hdict i hi'
      have hb := hdict (nm 0 - 1) hl
      rw [heq, hb] at ha
      omega
    simp [hij, hne, hdict i hi']

private theorem sparseImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

private theorem sparseImported_packedWeightedDelete_correct : (∀ (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id : ℕ),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    final.nm = Function.update (exactDeleteMemory nm base id) (base + id) 0 ∧
      final.rm = Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) ∧
      final.pc = 28 ∧ final.halted = false) :=
  packed_weighted_graph_specifications.1

private theorem sparseImported_packedWeightedDelete_perm : (∀ (s : ArithmeticState) (base id slot : ℕ)
    (hbase : 3 * s.nm 0 < base) (hpos : s.nm (base + id) = slot + 1)
    (hslot : slot < s.nm 0) (hId : ((readOutput s)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s).map Edge.id).Nodup),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id)) :=
  packed_weighted_graph_specifications.2.2.1

private theorem sparseImported_packedInsert_liveState : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base : ℕ) (hb : s.nr 2 = base) (e : Edge)
    (hid : s.nr 3 = e.id) (hu : s.nr 8 = e.u) (hv : s.nr 9 = e.v) (hw : s.rr 0 = e.weight)
    (hcap : 3*(s.nm 0+1) < base),
    let f := (arithmeticStep packedWeightedInsert)^[14] s
    f.pc = 14 ∧ f.halted = false ∧ readOutput f = readOutput s ++ [e] ∧
    (∀ id, f.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)) ∧
    (∀ i, i ≤ 3 ∨ 11 < i → f.nr i = s.nr i) ∧ f.rr = s.rr) :=
  packed_weighted_graph_specifications.2.2.2.2.2.1

private theorem sparseImported_packedDelete_liveState : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base id : ℕ) (hb : s.nr 2 = base)
    (hid : s.nr 3 = id),
    let f := (arithmeticStep packedWeightedDelete)^[28] s
    f.pc = 28 ∧ f.halted = false ∧
      f.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0 ∧
      f.rm = Function.update s.rm (s.nm (base+id)-1) (s.rm (s.nm 0-1)) ∧
      (∀ i, i ≤ 3 ∨ 19 < i → f.nr i = s.nr i)) :=
  packed_weighted_graph_specifications.2.2.2.2.2.2

theorem zeroGraph_nil (G : Graph) (h : ValidGraph 0 G) : G = [] := by
  cases G with
  | nil => rfl
  | cons e es => exact False.elim (Nat.not_lt_zero _ (h.2 e (by simp)).1)

theorem zeroGraph_rejects (m r : ℕ) (msg : EncodedUpdate) : deliver 0 m r false [] msg = none := by
  classical
  unfold deliver
  split
  · dsimp only
    split
    · rename_i h
      obtain ⟨_, hv, _⟩ := h
      have he := zeroGraph_nil _ hv
      simp at he
    · rfl
  · simp
  · rfl

/-- A delivered update preserves the graph invariants used by packed storage. -/
theorem weightedDeliver_valid {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (hg : ValidGraph n G) (hm : G.length ≤ m) (h : deliver n m r false G msg = some G') :
    ValidGraph n G' ∧ G'.length ≤ m := by
  classical
  unfold deliver at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      exact ⟨ok.2.1, ok.2.2.1⟩
    · contradiction
  · split at h
    · obtain rfl := Option.some.inj h
      refine ⟨⟨?_, fun e he => hg.2 e (List.mem_of_mem_filter he)⟩,
        (List.length_filter_le _ _).trans hm⟩
      exact ((List.filter_sublist (l := G)).map Edge.id).nodup hg.1
    · contradiction
  · contradiction

theorem weightedDeliver_cases {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m r false G msg = some G') :
    (∃ e : Edge, msg = ([0,e.id,e.u,e.v],[e.weight]) ∧ G' = G ++ [e]) ∨
      (∃ id, msg = ([1,id],[]) ∧ (∃ e ∈ G, e.id = id) ∧
        G' = G.filter (fun e => e.id ≠ id)) := by
  classical
  unfold deliver at h
  split at h
  · dsimp only at h
    split at h
    · rename_i id u v w _
      exact Or.inl ⟨⟨id,u,v,w⟩,rfl,(Option.some.inj h).symm⟩
    · contradiction
  · split at h
    · rename_i id he
      exact Or.inr ⟨id,rfl,he,(Option.some.inj h).symm⟩
    · contradiction
  · contradiction

private theorem dispatch_steps (P : OnlineProgram) (r n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ)
    (h0 : P[0]? = some (.core (.natConst 0 0)))
    (h1 : P[1]? = some (.inputNat 32 0))
    (h2 : P[2]? = some (.core (.natConst 1 1)))
    (h3 : P[3]? = some (.inputNat 25 1))
    (h4 : P[4]? = some (.core (.natBranch 32 0 6 5)))
    (h5 : P[5]? = some (.core (.natBranch 25 32 6 95))) :
    let ticks := if n = 0 then 5 else 6
    let q := interaction P n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m := by
  by_cases hn : n = 0
  · subst n
    simp [interaction, Function.iterate_succ_apply', onlineStep, arithmeticStep,
      List.getElem?_map, initialNatInput, h0,h1,h2,h3,h4]
  · have hn' : ¬n ≤ 0 := by omega
    by_cases hm : m ≤ n <;>
      simp [interaction, Function.iterate_succ_apply', onlineStep, arithmeticStep,
        List.getElem?_map, initialNatInput, h0,h1,h2,h3,h4,h5, hn, hn', hm]

theorem weighted_dispatch (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) :
    let ticks := if n = 0 then 5 else 6
    let q := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m :=
  dispatch_steps (unweightedSchedulerProgram child) r n m T ε G S ω rfl rfl rfl rfl rfl rfl

/-- Initialize the ID dictionary base and the three input cursors before
copying any original edges. Registers above 19 survive the packed kernels. -/
private theorem exact_setup_steps (P : OnlineProgram) (r n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = 6)
    (hh : s.machine.halted = false) (hd : s.done = false)
    (h6 : P[6]? = some (.core (.natConst 0 0)))
    (h7 : P[7]? = some (.core (.natConst 1 1)))
    (h8 : P[8]? = some (.inputNat 25 1))
    (h9 : P[9]? = some (.core (.natConst 7 2)))
    (h10 : P[10]? = some (.inputNat 41 7))
    (h11 : P[11]? = some (.core (.natAdd 2 25 25)))
    (h12 : P[12]? = some (.core (.natAdd 2 2 25)))
    (h13 : P[13]? = some (.core (.natAdd 2 2 1)))
    (h14 : P[14]? = some (.core (.natConst 48 3)))
    (h15 : P[15]? = some (.core (.natConst 49 1)))
    (h16 : P[16]? = some (.core (.natConst 50 0))) :
    let u := (onlineStep P n m r T ε G false S ω)^[11] s
    u.machine.pc = 17 ∧ u.work = s.work+11 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 0 = 0 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = 3*m+1 ∧
    u.machine.nr 41 = G.length ∧ u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.outputs = s.outputs ∧
    u.G = s.G ∧ u.history = s.history := by
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    initialNatInput, hd, hh, hp, h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16] <;> omega

theorem weighted_exact_setup (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = 6)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[11] s
    u.machine.pc = 17 ∧ u.work = s.work+11 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 0 = 0 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = 3*m+1 ∧
    u.machine.nr 41 = G.length ∧ u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.outputs = s.outputs ∧
    u.G = s.G ∧ u.history = s.history :=
  exact_setup_steps (unweightedSchedulerProgram child) r n m T ε G S ω s hp hh hd
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem zero_final_steps (P : OnlineProgram) (r m T : ℕ) (ε : ℝ) (S : Strategy)
    (ω : ℕ → ℝ) (t : InteractionState) (hpc : t.machine.pc = 17)
    (hl : t.machine.halted = false) (hd : t.done = false) (hout : t.outputs = [])
    (hg : t.G = []) (hw : t.work = 16) (hn : t.machine.nm = fun _ => 0)
    (hc : t.machine.nr 41 ≤ t.machine.nr 50)
    (hb : P[17]? = some (.core (.natBranch 41 50 42 18))) (hy : P[42]? = some .yield) :
    let u := (onlineStep P 0 m r T ε [] false S ω)^[2] t
    u.done = true ∧ u.outputs = [⟨[],[],18⟩] := by
  by_cases hT : T = 0 <;>
    simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
      hpc, hl, hd, hb, hy, hc, hout, hg, hw, hn, readOutput, hT, zeroGraph_rejects]

theorem weighted_zero_finishes (r m T : ℕ) (child : OnlineProgram) (ε : ℝ) (S : Strategy)
    (ω : ℕ → ℝ) :
    let u := interaction (unweightedSchedulerProgram child) 0 m r T ε [] false S ω 18
    u.done = true ∧ u.outputs = [⟨[],[],18⟩] := by
  let P := unweightedSchedulerProgram child
  let step := onlineStep P 0 m r T ε [] false S ω
  let initial : InteractionState := {G := []}
  have d := weighted_dispatch r 0 m T child ε [] S ω
  simp only [true_or, if_true] at d
  change (step^[18] initial).done = true ∧ (step^[18] initial).outputs = [⟨[],[],18⟩]
  rw [show 18 = 2+(11+5) by decide, Function.iterate_add_apply, Function.iterate_add_apply]
  change (step^[2] (step^[11] (step^[5] initial))).done = true ∧
    (step^[2] (step^[11] (step^[5] initial))).outputs = [⟨[],[],18⟩]
  change (step^[5] initial).machine.pc = 6 ∧ (step^[5] initial).work = 5 ∧
    (step^[5] initial).done = false ∧ (step^[5] initial).machine.halted = false ∧
    (step^[5] initial).G = [] ∧ (step^[5] initial).outputs = [] ∧
    (step^[5] initial).machine.nm = (fun _ => 0) ∧ (step^[5] initial).machine.rm = (fun _ => 0) ∧
    (step^[5] initial).machine.nr 32 = 0 ∧ (step^[5] initial).machine.nr 25 = m at d
  generalize step^[5] initial = q at d ⊢
  obtain ⟨hp, hw, hd, hh, hg, ho, hnm, _, _, _⟩ := d
  have setup := weighted_exact_setup r 0 m T child ε [] S ω q hp hh hd
  change (step^[11] q).machine.pc = 17 ∧ (step^[11] q).work = q.work+11 ∧
    (step^[11] q).machine.halted = false ∧ (step^[11] q).done = false ∧
    (step^[11] q).machine.nr 0 = 0 ∧ (step^[11] q).machine.nr 1 = 1 ∧
    (step^[11] q).machine.nr 2 = 3*m+1 ∧ (step^[11] q).machine.nr 41 = 0 ∧
    (step^[11] q).machine.nr 48 = 3 ∧ (step^[11] q).machine.nr 49 = 1 ∧
    (step^[11] q).machine.nr 50 = 0 ∧ (step^[11] q).machine.nm = q.machine.nm ∧
    (step^[11] q).machine.rm = q.machine.rm ∧ (step^[11] q).outputs = q.outputs ∧
    (step^[11] q).G = q.G ∧ (step^[11] q).history = q.history at setup
  generalize step^[11] q = t at setup ⊢
  obtain ⟨htpc, htw, hth, htd, _, _, _, hglen, _, _, hcopied, htn, _, hto, htg, _⟩ := setup
  have hc : t.machine.nr 41 ≤ t.machine.nr 50 := (hglen.trans hcopied.symm).le
  have hbranch : P[17]? = some (.core (.natBranch 41 50 42 18)) := rfl
  have hyield : P[42]? = some .yield := rfl
  have hpc : t.machine.pc = 17 := htpc
  have hl : t.machine.halted = false := hth
  have hd' : t.done = false := htd
  have hout : t.outputs = [] := hto.trans ho
  have hgraph : t.G = [] := htg.trans hg
  have hwork : t.work = 16 := htw.trans (congrArg (fun w : ℕ => w+11) hw)
  have hnm' : t.machine.nm = fun _ => 0 := htn.trans hnm
  exact zero_final_steps P r m T ε S ω t hpc hl hd' hout hgraph hwork hnm' hc hbranch hyield

/-- The delivery predicate may end the game early, but every call to the
yield instruction appends its snapshot and charges exactly one unit. -/
theorem weightedYield_append (P : OnlineProgram) (n m r T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hy : P[s.machine.pc]? = some .yield) :
    let u := onlineStep P n m r T ε G false S ω s
    u.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work+1⟩] ∧
    u.work = s.work+1 ∧ u.machine = {s.machine with pc := s.machine.pc+1} ∧
    (u.done = true ∨ ∃ msg, deliver n m r false s.G msg = some u.G ∧ u.message = msg) := by
  classical
  simp only [onlineStep, hd, hh, Bool.false_eq_true, or_self, if_false, hy]
  split
  · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
    · rename_i he
      exact ⟨rfl,rfl,rfl,Or.inr ⟨_,he,rfl⟩⟩

/-- The exact branch reads the tag and edge identifier using the two
fixed update offsets, then dispatches to the packed update block. -/
theorem weighted_exact_update_dispatch (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 43) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1)
    (tag id : ℕ) (hmsg : s.message.1.take 2 = [tag,id]) :
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[3] s
    u = {s with
      work := s.work+3
      machine := {s.machine with
        pc := if tag = 0 then 46 else 66
        nr := Function.update (Function.update s.machine.nr 10 tag) 3 id}} := by
  have h43 : (unweightedSchedulerProgram child)[43]? = some (.updateNat 10 0) := rfl
  have h44 : (unweightedSchedulerProgram child)[44]? = some (.updateNat 3 1) := rfl
  have h45 : (unweightedSchedulerProgram child)[45]? =
      some (.core (.natBranch 10 0 46 66)) := rfl
  have htag : s.message.1[0]? = some tag := by
    have h := congrArg (fun l : List ℕ => l[0]?) hmsg
    simpa [List.getElem?_take] using h
  have hid : s.message.1[1]? = some id := by
    have h := congrArg (fun l : List ℕ => l[1]?) hmsg
    simpa [List.getElem?_take] using h
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, h0, h1, htag, hid, h43, h44, h45]

theorem weighted_exact_reads_row (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length)
    (hp : s.machine.pc = 17) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hN : s.machine.nr 41 = G.length)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1)
    (hIndex : s.machine.nr 50 = i.val) :
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[9] s
    u.machine.pc = 26 ∧ u.work = s.work+9 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      u.done = false ∧ u.machine.halted = false ∧
      u.machine.nr 3 = G[i].id ∧ u.machine.nr 8 = G[i].u ∧ u.machine.nr 9 = G[i].v ∧
      u.machine.rr 0 = G[i].weight ∧ u.machine.nr 48 = 3*(i.val+1)+3 ∧
      u.machine.nr 49 = i.val+2 ∧ u.machine.nr 50 = i.val ∧
      u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
      u.machine.nr 0 = s.machine.nr 0 ∧ u.machine.nr 1 = 1 ∧
      u.machine.nr 2 = s.machine.nr 2 ∧ u.machine.nr 41 = G.length := by
  let P := unweightedSchedulerProgram child
  have h17 : P[17]? = some (.core (.natBranch 41 50 42 18)) := rfl
  have h18 : P[18]? = some (.inputNat 3 48) := rfl
  have h19 : P[19]? = some (.core (.natAdd 48 48 1)) := rfl
  have h20 : P[20]? = some (.inputNat 8 48) := rfl
  have h21 : P[21]? = some (.core (.natAdd 48 48 1)) := rfl
  have h22 : P[22]? = some (.inputNat 9 48) := rfl
  have h23 : P[23]? = some (.core (.natAdd 48 48 1)) := rfl
  have h24 : P[24]? = some (.inputReal 0 49) := rfl
  have h25 : P[25]? = some (.core (.natAdd 49 49 1)) := rfl
  dsimp only [P] at h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨hid, hu, hv, hw⟩ := weighted_input_fields n m ε G i
  have hNext := not_le.mpr i.isLt
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, hone, hN, hNat, hReal, hIndex, hNext,
    h17,h18,h19,h20,h21,h22,h23,h24,h25, hid, hu, hv, hw, Nat.add_assoc] <;> omega

/-- The two copies of packed insertion run with identical semantics, one
while reading the initial graph and one after a delivered insertion. -/
theorem weighted_exact_insert_block (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (entry : ℕ)
    (he : entry = 26 ∨ entry = 51) (hp : s.machine.pc = entry)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (e : Edge) (hid : s.machine.nr 3 = e.id) (hu : s.machine.nr 8 = e.u)
    (hv : s.machine.nr 9 = e.v) (hw : s.machine.rr 0 = e.weight)
    (hcap : s.machine.nm 0 + 1 ≤ m) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[14] s
    u.machine.pc = entry+14 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+14 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      readOutput u.machine = readOutput s.machine ++ [e] ∧
      (∀ id, u.machine.nm ((3*m+1)+id) =
        if id = e.id then s.machine.nm 0+1 else s.machine.nm ((3*m+1)+id)) ∧
      (∀ i, i ≤ 3 ∨ 11 < i → u.machine.nr i = s.machine.nr i) := by
  let P := unweightedSchedulerProgram child
  let leading := P.take entry
  let trailing := P.drop (entry+14)
  have hlength : leading.length = entry := by
    rcases he with rfl | rfl <;> rfl
  have hprogram : embedCoreBlock leading packedWeightedInsert trailing = P := by
    rcases he with rfl | rfl <;> rfl
  let localState := {s with machine := {s.machine with pc := 0}}
  let result := (arithmeticStep packedWeightedInsert)^[14] localState.machine
  have ⟨hpc, hhalt, hout, hdict, hreg, _⟩ :=
    sparseImported_packedInsert_liveState localState.machine rfl hh h0 h1 (3*m+1) hb e hid hu hv hw (by
      change 3*(s.machine.nm 0+1) < 3*m+1
      omega)
  have run := sparseImported_embedCoreBlock_liveRun leading packedWeightedInsert trailing n m r T ε G false
    S ω localState 14 hd hhalt
  rw [hprogram] at run
  change (onlineStep P n m r T ε G false S ω)^[14]
    {s with machine := {s.machine with pc := leading.length+0}} =
    {s with machine := {result with pc := leading.length+result.pc}, work := s.work+14} at run
  have hstart : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    cases s
    congr 1
    rw [hlength, Nat.add_zero, ← hp]
  rw [hstart] at run
  dsimp only
  rw [run]
  exact ⟨by rw [hlength, hpc], hd, hhalt, rfl, rfl, rfl, hout, hdict, hreg⟩

/-- After an initial copy the scan advances its edge counter and returns
to the loop header. The packed output and the dictionary remain accessible. -/
theorem weighted_exact_advance_scan (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 40) (hd : s.done = false) (hh : s.machine.halted = false)
    (h1 : s.machine.nr 1 = 1) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[2] s
    u = {s with
      work := s.work+2
      machine := {s.machine with
        pc := 17
        nr := Function.update s.machine.nr 50 (s.machine.nr 50+1)}} := by
  have h40 : (unweightedSchedulerProgram child)[40]? =
      some (.core (.natAdd 50 50 1)) := rfl
  have h41 : (unweightedSchedulerProgram child)[41]? = some (.core (.jump 17)) := rfl
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, h1, h40, h41, Nat.add_assoc]

/-- The dictionary is needed only on live IDs. Delivery provides the
membership witness before the program attempts a deletion. -/

private theorem weightedPacked_getId (s : ArithmeticState) {i : ℕ} (hi : i < s.nm 0) :
    ((readOutput s)[i]?).map Edge.id = some (s.nm (3*i+1)) := by
  simp [readOutput, hi]

theorem weightedPacked_find {base : ℕ} {s : ArithmeticState} {G : Graph} {id : ℕ}
    (hIndex : WeightedPackedIndex base s) (hOutput : (readOutput s).Perm G)
    (hLive : ∃ e ∈ G, e.id = id) :
    ∃ i < s.nm 0, s.nm (base+id) = i+1 ∧ ((readOutput s)[i]?).map Edge.id = some id := by
  obtain ⟨e, he, hID⟩ := hLive
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hOutput.mem_iff.mpr he)
  have hlen : (readOutput s).length = s.nm 0 := by simp [readOutput]
  have hir : i < s.nm 0 := by
    rw [← hlen]
    by_contra! hlo
    rw [List.getElem?_eq_none hlo] at hi
    contradiction
  have he' : ((readOutput s)[i]?).map Edge.id = some id := by simp [hi,hID]
  have hraw := Option.some.inj ((weightedPacked_getId s hir).symm.trans he')
  exact ⟨i, hir, hraw ▸ hIndex i hir, he'⟩

theorem weightedPacked_insertIndex {base : ℕ} {s u : ArithmeticState} {e : Edge}
    (hIndex : WeightedPackedIndex base s) (hFresh : e.id ∉ (readOutput s).map Edge.id)
    (hOutput : readOutput u = readOutput s ++ [e])
    (hDict : ∀ id, u.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)) :
    WeightedPackedIndex base u := by
  have hLen (p : ArithmeticState) : (readOutput p).length = p.nm 0 := by simp [readOutput]
  have hu : u.nm 0 = s.nm 0+1 := by
    simpa [hLen] using congrArg List.length hOutput
  intro i hi
  by_cases hp : i < s.nm 0
  · have hsrc : ((readOutput u)[i]?).map Edge.id = ((readOutput s)[i]?).map Edge.id := by
      rw [hOutput, List.getElem?_append_left (by simpa only [hLen] using hp)]
    have heq := Option.some.inj ((weightedPacked_getId u hi).symm.trans
      (hsrc.trans (weightedPacked_getId s hp)))
    have hne : s.nm (3*i+1) ≠ e.id := by
      intro hsame
      apply hFresh
      apply List.mem_iff_getElem?.mpr
      exact ⟨i, by rw [List.getElem?_map, weightedPacked_getId s hp, hsame]⟩
    rw [heq, hDict, if_neg hne]
    exact hIndex i hp
  · have heq : i = s.nm 0 := by omega
    subst i
    have hs : ((readOutput u)[s.nm 0]?).map Edge.id = some e.id := by
      rw [hOutput, List.getElem?_append_right (by simp [hLen]), hLen, Nat.sub_self]
      rfl
    have hid := Option.some.inj ((weightedPacked_getId u hi).symm.trans hs)
    rw [hid, hDict, if_pos rfl]

theorem weightedPacked_deleteIndex {base id slot : ℕ} {s u : ArithmeticState}
    (hIndex : WeightedPackedIndex base s) (hbase : 3*s.nm 0 < base)
    (hpos : s.nm (base+id) = slot+1) (hslot : slot < s.nm 0)
    (hnm : u.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0)
    (hout : (readOutput u).Perm ((readOutput s).filter fun e => e.id ≠ id)) :
    WeightedPackedIndex base u := by
  have hzero : u.nm 0 = exactDeleteMemory s.nm base id 0 := by
    rw [hnm, Function.update_of_ne (by omega)]
  have hcount : u.nm 0 = s.nm 0-1 := hzero.trans (exactDeleteMemory_count _ _ _)
  intro i hi
  have hrow : u.nm (3*i+1) = exactDeleteMemory s.nm base id (3*i+1) := by
    rw [hnm, Function.update_of_ne (by omega)]
  have hne : u.nm (3*i+1) ≠ id := by
    intro heq
    have hlt : i < (readOutput u).length := by simpa [readOutput] using hi
    let e := (readOutput u)[i]
    have hmem : e ∈ (readOutput s).filter (fun e => e.id ≠ id) :=
      hout.mem_iff.mp (List.getElem_mem hlt)
    have hID : e.id = id := by
      have h := weightedPacked_getId u hi
      simpa [List.getElem?_eq_getElem hlt, e, heq] using h
    have hne' := (List.mem_filter.mp hmem).2
    simp [hID] at hne'
  have hgoal : u.nm (base+u.nm (3*i+1)) =
      exactDeleteMemory s.nm base id (base+exactDeleteMemory s.nm base id (3*i+1)) := by
    calc
      _ = exactDeleteMemory s.nm base id (base+u.nm (3*i+1)) :=
        (congrFun hnm _).trans (by rw [Function.update_of_ne (by omega)])
      _ = _ := by rw [hrow]
  rw [hgoal]
  exact exactDeleteMemory_preserves_index s.nm base id slot hbase hpos hslot hIndex i
    (by simpa only [← hzero] using hi)

/-- A live deletion first copies the packed tail over the removed row and
then clears the removed identifier from the dictionary. -/
theorem weighted_exact_delete_block (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 66) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (id : ℕ) (hid : s.machine.nr 3 = id) (hlen : s.machine.nm 0 ≤ m)
    (slot : ℕ) (hslot : slot < s.machine.nm 0)
    (hpos : s.machine.nm (3*m+1+id) = slot+1)
    (hID : ((readOutput s.machine)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s.machine).map Edge.id).Nodup) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[28] s
    u.machine.pc = 94 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+28 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      (readOutput u.machine).Perm ((readOutput s.machine).filter fun e => e.id ≠ id) ∧
      u.machine.nm = Function.update (exactDeleteMemory s.machine.nm (3*m+1) id) (3*m+1+id) 0 ∧
      (∀ i, i ≤ 3 ∨ 19 < i → u.machine.nr i = s.machine.nr i) := by
  let P := unweightedSchedulerProgram child
  let leading := P.take 66
  let trailing := P.drop 94
  have hlength : leading.length = 66 := rfl
  have hprogram : embedCoreBlock leading packedWeightedDelete trailing = P := rfl
  let localState := {s with machine := {s.machine with pc := 0}}
  let result := (arithmeticStep packedWeightedDelete)^[28] localState.machine
  obtain ⟨hpc, hhalt, hnm, hrm, hregs⟩ :=
    sparseImported_packedDelete_liveState localState.machine rfl hh h0 h1 (3*m+1) id hb hid
  have run := sparseImported_embedCoreBlock_liveRun leading packedWeightedDelete trailing n m r T ε G false
    S ω localState 28 hd hhalt
  rw [hprogram] at run
  change (onlineStep P n m r T ε G false S ω)^[28]
    {s with machine := {s.machine with pc := leading.length+0}} =
    {s with machine := {result with pc := leading.length+result.pc}, work := s.work+28} at run
  have hstart : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    cases s
    congr 1
    rw [hlength, Nat.add_zero, ← hp]
  rw [hstart] at run
  have hbase : 3*s.machine.nm 0 < 3*m+1 := by omega
  have hcanonical := sparseImported_packedWeightedDelete_perm s.machine (3*m+1) id slot hbase hpos hslot hID hnd
  let canonical := (arithmeticStep packedWeightedDelete)^[28]
    {nr := exactDeleteRegisters (3*m+1) id, nm := s.machine.nm, rm := s.machine.rm}
  have hc := sparseImported_packedWeightedDelete_correct s.machine.nm s.machine.rm (3*m+1) id
  have hout : readOutput result = readOutput canonical := by
    unfold readOutput
    rw [hnm, hrm, show canonical.nm = _ from hc.1, show canonical.rm = _ from hc.2.1]
  dsimp only
  rw [run]
  refine ⟨by rw [hlength, hpc], hd, hhalt, rfl, rfl, rfl, ?_, hnm, hregs⟩
  change (readOutput result).Perm _
  rw [hout]
  exact hcanonical

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (G : Graph) (h : ValidGraph 0 G),
    G = []) ∧
  (∀ (m r : ℕ) (msg : EncodedUpdate),
    deliver 0 m r false [] msg = none) ∧
  (∀ {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (hg : ValidGraph n G) (hm : G.length ≤ m) (h : deliver n m r false G msg = some G'),
    ValidGraph n G' ∧ G'.length ≤ m) ∧
  (∀ {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m r false G msg = some G'),
    (∃ e : Edge, msg = ([0,e.id,e.u,e.v],[e.weight]) ∧ G' = G ++ [e]) ∨
      (∃ id, msg = ([1,id],[]) ∧ (∃ e ∈ G, e.id = id) ∧
        G' = G.filter (fun e => e.id ≠ id))) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ),
    let ticks := if n = 0 then 5 else 6
    let q := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = 6)
    (hh : s.machine.halted = false) (hd : s.done = false),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[11] s
    u.machine.pc = 17 ∧ u.work = s.work+11 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 0 = 0 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = 3*m+1 ∧
    u.machine.nr 41 = G.length ∧ u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.outputs = s.outputs ∧
    u.G = s.G ∧ u.history = s.history) ∧
  (∀ (r m T : ℕ) (child : OnlineProgram) (ε : ℝ) (S : Strategy)
    (ω : ℕ → ℝ),
    let u := interaction (unweightedSchedulerProgram child) 0 m r T ε [] false S ω 18
    u.done = true ∧ u.outputs = [⟨[],[],18⟩]) ∧
  (∀ (P : OnlineProgram) (n m r T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hy : P[s.machine.pc]? = some .yield),
    let u := onlineStep P n m r T ε G false S ω s
    u.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work+1⟩] ∧
    u.work = s.work+1 ∧ u.machine = {s.machine with pc := s.machine.pc+1} ∧
    (u.done = true ∨ ∃ msg, deliver n m r false s.G msg = some u.G ∧ u.message = msg)) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 43) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1)
    (tag id : ℕ) (hmsg : s.message.1.take 2 = [tag,id]),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[3] s
    u = {s with
      work := s.work+3
      machine := {s.machine with
        pc := if tag = 0 then 46 else 66
        nr := Function.update (Function.update s.machine.nr 10 tag) 3 id}}) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length)
    (hp : s.machine.pc = 17) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hN : s.machine.nr 41 = G.length)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1)
    (hIndex : s.machine.nr 50 = i.val),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[9] s
    u.machine.pc = 26 ∧ u.work = s.work+9 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      u.done = false ∧ u.machine.halted = false ∧
      u.machine.nr 3 = G[i].id ∧ u.machine.nr 8 = G[i].u ∧ u.machine.nr 9 = G[i].v ∧
      u.machine.rr 0 = G[i].weight ∧ u.machine.nr 48 = 3*(i.val+1)+3 ∧
      u.machine.nr 49 = i.val+2 ∧ u.machine.nr 50 = i.val ∧
      u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
      u.machine.nr 0 = s.machine.nr 0 ∧ u.machine.nr 1 = 1 ∧
      u.machine.nr 2 = s.machine.nr 2 ∧ u.machine.nr 41 = G.length) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (entry : ℕ)
    (he : entry = 26 ∨ entry = 51) (hp : s.machine.pc = entry)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (e : Edge) (hid : s.machine.nr 3 = e.id) (hu : s.machine.nr 8 = e.u)
    (hv : s.machine.nr 9 = e.v) (hw : s.machine.rr 0 = e.weight)
    (hcap : s.machine.nm 0 + 1 ≤ m),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[14] s
    u.machine.pc = entry+14 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+14 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      readOutput u.machine = readOutput s.machine ++ [e] ∧
      (∀ id, u.machine.nm ((3*m+1)+id) =
        if id = e.id then s.machine.nm 0+1 else s.machine.nm ((3*m+1)+id)) ∧
      (∀ i, i ≤ 3 ∨ 11 < i → u.machine.nr i = s.machine.nr i)) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 40) (hd : s.done = false) (hh : s.machine.halted = false)
    (h1 : s.machine.nr 1 = 1),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[2] s
    u = {s with
      work := s.work+2
      machine := {s.machine with
        pc := 17
        nr := Function.update s.machine.nr 50 (s.machine.nr 50+1)}}) ∧
  (∀ {base : ℕ} {s : ArithmeticState} {G : Graph} {id : ℕ}
    (hIndex : WeightedPackedIndex base s) (hOutput : (readOutput s).Perm G)
    (hLive : ∃ e ∈ G, e.id = id),
    ∃ i < s.nm 0, s.nm (base+id) = i+1 ∧ ((readOutput s)[i]?).map Edge.id = some id) ∧
  (∀ {base : ℕ} {s u : ArithmeticState} {e : Edge}
    (hIndex : WeightedPackedIndex base s) (hFresh : e.id ∉ (readOutput s).map Edge.id)
    (hOutput : readOutput u = readOutput s ++ [e])
    (hDict : ∀ id, u.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)),
    WeightedPackedIndex base u) ∧
  (∀ {base id slot : ℕ} {s u : ArithmeticState}
    (hIndex : WeightedPackedIndex base s) (hbase : 3*s.nm 0 < base)
    (hpos : s.nm (base+id) = slot+1) (hslot : slot < s.nm 0)
    (hnm : u.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0)
    (hout : (readOutput u).Perm ((readOutput s).filter fun e => e.id ≠ id)),
    WeightedPackedIndex base u) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 66) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (id : ℕ) (hid : s.machine.nr 3 = id) (hlen : s.machine.nm 0 ≤ m)
    (slot : ℕ) (hslot : slot < s.machine.nm 0)
    (hpos : s.machine.nm (3*m+1+id) = slot+1)
    (hID : ((readOutput s.machine)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s.machine).map Edge.id).Nodup),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[28] s
    u.machine.pc = 94 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+28 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      (readOutput u.machine).Perm ((readOutput s.machine).filter fun e => e.id ≠ id) ∧
      u.machine.nm = Function.update (exactDeleteMemory s.machine.nm (3*m+1) id) (3*m+1+id) 0 ∧
      (∀ i, i ≤ 3 ∨ 19 < i → u.machine.nr i = s.machine.nr i)) :=
  ⟨@zeroGraph_nil,
    @zeroGraph_rejects,
    @weightedDeliver_valid,
    @weightedDeliver_cases,
    @weighted_dispatch,
    @weighted_exact_setup,
    @weighted_zero_finishes,
    @weightedYield_append,
    @weighted_exact_update_dispatch,
    @weighted_exact_reads_row,
    @weighted_exact_insert_block,
    @weighted_exact_advance_scan,
    @weightedPacked_find,
    @weightedPacked_insertIndex,
    @weightedPacked_deleteIndex,
    @weighted_exact_delete_block⟩

#print axioms solution
