-- Prove2me | solution 1 for SellSuppInfo.value_vectors_compact_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:14:30.385752+00:00
-- url     : https://prove2.me/submissions/afb53166-9695-4066-a3f4-003994f5b714

import Theorems.hex_42.hex_bb.Thm_SellSuppInfo_unitInterval_section_split
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model

open MeasureTheory Set SellSuppInfo
variable {Ω A ι : Type*} [Fintype Ω] [Fintype A] [Fintype ι]

private theorem split_parts {J : Type*} (ids : Finset J) (hids : ids.Nonempty)
    (s : Set unitInterval) (hs : MeasurableSet s) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hm : ∑ j ∈ ids, w j = volume.real s) :
    ∃ t : J → Set unitInterval,
      (∀ j ∈ ids, MeasurableSet (t j) ∧ volume.real (t j) = w j) ∧
      (ids : Set J).PairwiseDisjoint t ∧ (⋃ j ∈ ids, t j) = s := by
  classical
  induction ids using Finset.induction_on generalizing s with
  | empty => simp at hids
  | @insert i ids hi ih =>
    by_cases he : ids.Nonempty
    · rw [Finset.sum_insert hi] at hm
      have hle : w i ≤ volume.real s := by linarith [Finset.sum_nonneg (s := ids) (fun j _ => hw j)]
      obtain ⟨e,hes,hem,hew⟩ := unitInterval_section_split s hs (w i) (hw i) hle
      have hrest : ∑ j ∈ ids, w j = volume.real (s \ e) := by rw [measureReal_sdiff hes hem,hew]; linarith
      obtain ⟨t,ht,hd,hu⟩ := ih he (s \ e) (hs.diff hem) hrest
      let t' := Function.update t i e
      have hsub {j} (hj : j ∈ ids) : t j ⊆ s \ e := hu ▸ subset_biUnion_of_mem hj
      refine ⟨t',?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simpa [t'] using And.intro hem hew
        · simpa [t',Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using ht j hj
      · intro j hj k hk hne
        change Disjoint (t' j) (t' k)
        rcases Finset.mem_insert.mp hj with rfl|hj
        · have hk' := (Finset.mem_insert.mp hk).resolve_left hne.symm
          simp only [t',Function.update_self,Function.update_of_ne hne.symm]
          exact disjoint_left.mpr fun x hx hy => (hsub hk' hy).2 hx
        · rcases Finset.mem_insert.mp hk with rfl|hk
          · simp only [t',Function.update_self,Function.update_of_ne hne]
            exact disjoint_left.mpr fun x hx hy => (hsub ((Finset.mem_insert.mp hj).resolve_left hne) hx).2 hy
          · simpa [t',Function.update_of_ne (ne_of_mem_of_not_mem hj hi),
              Function.update_of_ne (ne_of_mem_of_not_mem hk hi)] using (show Disjoint (t j) (t k) from hd hj hk hne)
      · have htu : ⋃ j ∈ ids, t' j = s \ e := by
          rw [← hu]
          exact iUnion₂_congr fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
        rw [Finset.set_biUnion_insert,htu,show t' i = e from Function.update_self ..,union_diff_cancel hes]
    · have h := Finset.not_nonempty_iff_eq_empty.mp he
      subst ids
      refine ⟨fun _ => s,?_,?_,?_⟩ <;> simp_all

private noncomputable def report (π : Signal Ω) (x : Ω × unitInterval) : π.msgs :=
  let h := Set.eq_univ_iff_forall.mp π.isPartition.2.2 x
  let ex := Set.mem_iUnion₂.mp h
  ⟨ex.choose,ex.choose_spec.1⟩

private theorem mem_report (π : Signal Ω) (x : Ω × unitInterval) : x ∈ (report π x).val :=
  (Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp π.isPartition.2.2 x)).choose_spec.2

private theorem report_eq (π : Signal Ω) (x : Ω × unitInterval) (s : π.msgs) :
    report π x = s ↔ x ∈ s.val := by
  constructor
  · intro h; simpa [← h] using mem_report π x
  · intro hx
    by_contra hn
    exact disjoint_left.mp (π.isPartition.2.1 (report π x).property s.property
      (fun h => hn (Subtype.ext h))) (mem_report π x) hx

private noncomputable def ctx (π : ι → Signal Ω) (x : Ω × unitInterval) := fun i => report (π i) x

private def atom (π : ι → Signal Ω) (c : ∀ i, (π i).msgs) (ω : Ω) :
    Set unitInterval := {x | ctx π (ω,x) = c}

private theorem atom_meas (π : ι → Signal Ω) (c : ∀ i, (π i).msgs) (ω : Ω) :
    MeasurableSet (atom π c ω) := by
  have he : atom π c ω = ⋂ i, sec (c i).val ω := by
    ext x
    simp only [atom,mem_setOf_eq,mem_iInter]
    exact ⟨fun h i => (report_eq ..).mp (congrFun h i),
      fun h => funext fun i => (report_eq ..).mpr (h i)⟩
  rw [he]
  exact MeasurableSet.iInter fun i => ((π i).isPartition.1 _ (c i).property).2 ω

private theorem volume_partition {K : Type*} [Fintype K] (cells : K → Set unitInterval)
    (hm : ∀ k, MeasurableSet (cells k)) (hd : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (s : Set unitInterval) (hs : MeasurableSet s) (ht : ∀ x ∈ s, ∃ k, x ∈ cells k) :
    ∑ k, volume.real (s ∩ cells k) = volume.real s := by
  have hu : ⋃ k ∈ (Finset.univ : Finset K), s ∩ cells k = s := by
    ext x
    rw [Set.mem_iUnion₂]
    exact ⟨fun ⟨_,_,h,_⟩ => h,fun h => by obtain ⟨k,hk⟩ := ht x h; exact ⟨k,Finset.mem_univ _,h,hk⟩⟩
  rw [← measureReal_biUnion_finset,hu]
  · intro j _ k _ hjk
    exact (hd hjk).mono inter_subset_right inter_subset_right
  · exact fun k _ => hs.inter (hm k)

private def actionLabels (π : ι → Signal Ω) (A : Type*) := ∀ i, (π i).msgs → A

private def labelCell {J : Type*} (L : Ω × unitInterval → J) (j : J) :
    Set (Ω × unitInterval) := {x | L x = j}

private theorem signal_of_labels {J : Type*} [Fintype J] (L : Ω × unitInterval → J)
    (hm : ∀ j, SectionsMeasurable (labelCell L j)) :
    ∃ σ : Signal Ω, ∀ (g : Set (Ω × unitInterval) → ℝ), g ∅ = 0 →
      ∑ s ∈ σ.msgs, g s = ∑ j, g (labelCell L j) := by
  classical
  let K := Finset.univ.filter (fun j => (labelCell L j).Nonempty)
  let P := K.image (labelCell L)
  have inj : Set.InjOn (labelCell L) (K : Set _) := by
    intro i hi j _ he
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
    have hx' : x ∈ labelCell L j := he ▸ hx
    exact hx.symm.trans hx'
  refine ⟨⟨P,?_⟩,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(Finset.mem_filter.mp hj).2,hm j⟩
    · intro p hp q hq hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact disjoint_left.mpr fun x hx hy => hn (congrArg _ (hx.symm.trans hy))
    · apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨L x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩,rfl⟩,rfl⟩
  · intro g hg
    change ∑ s ∈ K.image _, g s = _
    rw [Finset.sum_image inj]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hj'
    have hem : labelCell L j = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => hj' (Finset.mem_filter.mpr ⟨hj,h⟩))
    rw [hem,hg]

private abbrev Context (π : ι → Signal Ω) := ∀ i, (π i).msgs

private theorem realize {J : Type*} [Fintype J] [Nonempty J] (π : ι → Signal Ω)
    (w : Ω → Context π → J → ℝ) (hw : ∀ ω c j, 0 ≤ w ω c j)
    (hsum : ∀ ω c, ∑ j, w ω c j = volume.real (atom π c ω)) :
    ∃ L : Ω × unitInterval → J,
      (∀ j, SectionsMeasurable (labelCell L j)) ∧
      ∀ ω c j, volume.real (atom π c ω ∩ sec (labelCell L j) ω) = w ω c j := by
  classical
  have split (ω c) := split_parts Finset.univ Finset.univ_nonempty
    (atom π c ω) (atom_meas π c ω) (w ω c) (hw ω c) (hsum ω c)
  choose t ht hd hu using split
  have mem {ω c j x} (h : x ∈ t ω c j) : x ∈ atom π c ω :=
    hu ω c ▸ Set.mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,h⟩
  have ex (p : Ω × unitInterval) : ∃ j, p.2 ∈ t p.1 (ctx π p) j := by
    have h : p.2 ∈ atom π (ctx π p) p.1 := rfl
    rw [← hu] at h
    simpa using h
  let L := fun p => (ex p).choose
  have iff_cell {ω c j x} : x ∈ t ω c j ↔ ctx π (ω,x) = c ∧ L (ω,x) = j := by
    constructor
    · intro hx
      have hc : ctx π (ω,x) = c := mem hx
      refine ⟨hc,?_⟩
      by_contra hn
      have hx' := (ex (ω,x)).choose_spec
      change x ∈ t ω (ctx π (ω,x)) (L (ω,x)) at hx'
      rw [hc] at hx'
      exact disjoint_left.mp (hd ω c (Finset.mem_univ _) (Finset.mem_univ _) hn) hx' hx
    · rintro ⟨rfl,rfl⟩
      exact (ex (ω,x)).choose_spec
  refine ⟨L,?_,?_⟩
  · intro j ω
    have he : sec (labelCell L j) ω = ⋃ c, t ω c j := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun h => ⟨_,iff_cell.mpr ⟨rfl,h⟩⟩,fun ⟨_,h⟩ => (iff_cell.mp h).2⟩
    rw [he]
    exact MeasurableSet.iUnion fun c => (ht ω c j (Finset.mem_univ _)).1
  · intro ω c j
    rw [show atom π c ω ∩ sec (labelCell L j) ω = t ω c j from Set.ext fun _ => iff_cell.symm]
    exact (ht ω c j (Finset.mem_univ _)).2

private noncomputable def weights {J : Type*} (π : ι → Signal Ω) (L : Ω × unitInterval → J)
    (ω : Ω) (c : Context π) (j : J) : ℝ :=
  volume.real (atom π c ω ∩ sec (labelCell L j) ω)

private theorem weights_sum {J : Type*} [Fintype J] (π : ι → Signal Ω)
    (L : Ω × unitInterval → J) (hm : ∀ j, SectionsMeasurable (labelCell L j))
    (ω c) : ∑ j, weights π L ω c j = volume.real (atom π c ω) :=
  volume_partition _ (fun j => hm j ω)
    (fun _ _ hij => disjoint_left.mpr fun x hx hy => hij (hx.symm.trans hy))
    _ (atom_meas π c ω) (fun x _ => ⟨L (ω,x),rfl⟩)

private noncomputable def score {J : Type*} (D : DecisionProblem Ω A) (π : ι → Signal Ω)
    (w : Ω → Context π → J → ℝ) (j : J) (i : ι) (s : (π i).msgs) (a : A) : ℝ := by
  classical
  exact ∑ ω, D.μ0 ω * (∑ c, if c i = s then w ω c j else 0) * D.u a ω

private theorem score_weights {J : Type*} (D : DecisionProblem Ω A) (π : ι → Signal Ω)
    (L : Ω × unitInterval → J) (hm : ∀ j, SectionsMeasurable (labelCell L j))
    (j : J) (i : ι) (s : (π i).msgs) (a : A) :
    score D π (weights π L) j i s a = payoffAt D (labelCell L j ∩ s.val) a := by
  classical
  unfold score payoffAt
  apply Finset.sum_congr rfl
  intro ω _
  congr 2
  let e := sec (labelCell L j ∩ s.val) ω
  have h := volume_partition (fun c => atom π c ω) (fun c => atom_meas π c ω)
    (fun x y hxy => disjoint_left.mpr fun z hx hy => hxy (hx.symm.trans hy)) e
    ((hm j ω).inter (((π i).isPartition.1 _ s.property).2 ω)) (fun x _ => ⟨ctx π (ω,x),rfl⟩)
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro c _
  by_cases he : c i = s
  · rw [if_pos he]
    unfold weights
    congr 1
    ext x
    have hsel (hx : x ∈ atom π c ω) : (ω,x) ∈ s.val := (report_eq ..).mp ((congrFun hx i).trans he)
    exact ⟨fun ⟨hc,hl⟩ => ⟨⟨hl,hsel hc⟩,hc⟩,fun ⟨⟨hl,_⟩,hc⟩ => ⟨hc,hl⟩⟩
  · rw [if_neg he]
    have empty : e ∩ atom π c ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      he ((congrFun hx.2 i).symm.trans ((report_eq ..).mpr hx.1.2))
    simp [empty]

noncomputable section
open scoped Classical
private abbrev Prof (π : ι → Signal Ω) (A : Type*) := ∀ i, (π i).msgs → A
private abbrev MatrixSpace (π : ι → Signal Ω) (A : Type*) := Ω → Context π → Prof π A → ℝ

private def good (D : DecisionProblem Ω A) (π : ι → Signal Ω) : Set (MatrixSpace π A) :=
  {w | (∀ ω c j, 0 ≤ w ω c j) ∧ (∀ ω c, ∑ j, w ω c j = volume.real (atom π c ω)) ∧
    ∀ j i s a, score D π w j i s a ≤ score D π w j i s (j i s)}

private noncomputable def output (D : DecisionProblem Ω A) (π : ι → Signal Ω) (w : MatrixSpace π A) :
    ι → ℝ := fun i => (∑ j, ∑ s : (π i).msgs, score D π w j i s (j i s)) - U D (π i)

private theorem good_realized [Nonempty A] (D : DecisionProblem Ω A) (π : ι → Signal Ω)
    (w : MatrixSpace π A) (hw : w ∈ good D π) :
    ∃ σ : Signal Ω, ∀ i, V D σ (π i) = output D π w i := by
  classical
  obtain ⟨L,hm,he⟩ := realize π w hw.1 hw.2.1
  have heq : weights π L = w := funext fun ω => funext fun c => funext fun j => he ω c j
  obtain ⟨σ,hσ⟩ := signal_of_labels L hm
  have hscore (j i s a) := score_weights D π L hm j i s a
  simp_rw [heq] at hscore
  refine ⟨σ,fun i => ?_⟩
  unfold V Ujoin output
  congr 1
  rw [hσ _ (by simp [msgValue,payoffAt,condProb,sec])]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro s _
  rw [hscore]
  apply le_antisymm
  · apply ciSup_le
    intro a
    rw [← hscore,← hscore]
    exact hw.2.2 j i s a
  · exact le_ciSup (Set.finite_range _).bddAbove _

private theorem compressed_score {J K : Type*} [Fintype J] [DecidableEq K]
    (D : DecisionProblem Ω A) (π : ι → Signal Ω) (w : Ω → Context π → J → ℝ)
    (p : J → K) (k : K) (i : ι) (s : (π i).msgs) (a : A) :
    score D π (fun ω c k => ∑ j, if p j = k then w ω c j else 0) k i s a =
      ∑ j, if p j = k then score D π w j i s a else 0 := by
  classical
  unfold score
  simp_rw [← Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_comm]

private theorem realized_good [Nonempty A] (D : DecisionProblem Ω A) (π : ι → Signal Ω)
    (σ : Signal Ω) :
    ∃ w ∈ good D π, ∀ i, output D π w i = V D σ (π i) := by
  classical
  let L := report σ
  have label (j : σ.msgs) : labelCell L j = j.val := Set.ext fun x => report_eq σ x j
  have hm (j) : SectionsMeasurable (labelCell L j) := label j ▸ (σ.isPartition.1 _ j.property).2
  let u := weights π L
  have opt (j : σ.msgs) (i) (s : (π i).msgs) : ∃ a : A, ∀ b,
      score D π u j i s b ≤ score D π u j i s a := by
    obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image (score D π u j i s) Finset.univ_nonempty
    exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩
  choose p hp using opt
  let w : MatrixSpace π A := fun ω c k => ∑ j, if p j = k then u ω c j else 0
  have hs (j i s a) : score D π u j i s a = payoffAt D (j.val ∩ s.val) a := by
    simpa only [label] using score_weights D π L hm j i s a
  have group (k i s a) := compressed_score D π u p k i s a
  refine ⟨w,⟨?_,?_,?_⟩,?_⟩
  · intro ω c j
    exact Finset.sum_nonneg fun k _ => by split <;> first | exact measureReal_nonneg | exact le_rfl
  · intro ω c
    unfold w
    rw [Finset.sum_comm]
    simpa using weights_sum π L hm ω c
  · intro k i s a
    change score D π _ k i s a ≤ score D π _ k i s (k i s)
    rw [group,group]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : p j = k
    · simp only [if_pos h]; simpa only [← h] using hp j i s a
    · simp [h]
  · intro i
    unfold output V Ujoin
    congr 1
    conv_rhs => rw [← Finset.sum_coe_sort]
    dsimp only [w]
    simp_rw [group]
    conv_lhs => enter [2,k]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [hs]
    apply le_antisymm (le_ciSup (Set.finite_range _).bddAbove _)
    apply ciSup_le
    intro a
    rw [← hs,← hs]
    exact hp j i s a

private theorem score_combo (D : DecisionProblem Ω A) (π : ι → Signal Ω)
    (w v : MatrixSpace π A) (a b : ℝ) (j i s d) :
    score D π (a • w + b • v) j i s d = a * score D π w j i s d + b * score D π v j i s d := by
  classical
  simp only [score,← Finset.sum_filter,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro ω _ <;> simp only [← Finset.mul_sum] <;> ring

theorem solution (D : DecisionProblem Ω A) (π : ι → Signal Ω) :
    IsCompact (range (fun σ : Signal Ω => fun i => V D σ (π i))) ∧
    Convex ℝ (range (fun σ : Signal Ω => fun i => V D σ (π i))) := by
  classical
  haveI : Nonempty Ω := by by_contra! he; have h := D.μ0_sum; simp at h
  haveI : Nonempty A := Nonempty.map D.aStar inferInstance
  have eqn : range (fun σ : Signal Ω => fun i => V D σ (π i)) = output D π '' good D π := by
    ext z
    constructor
    · rintro ⟨σ,rfl⟩
      obtain ⟨w,hw,h⟩ := realized_good D π σ
      exact ⟨w,hw,funext h⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨σ,h⟩ := good_realized D π w hw
      exact ⟨σ,funext h⟩
  rw [eqn]
  have cont (j i s a) : Continuous (fun w : MatrixSpace π A => score D π w j i s a) := by
    simp only [score,← Finset.sum_filter]; fun_prop
  have closed : IsClosed (good D π) := by
    unfold good
    apply IsClosed.inter
    · change IsClosed {w : MatrixSpace π A | ∀ ω c j, 0 ≤ w ω c j}
      simp only [Set.ofPred_forall]
      repeat' apply isClosed_iInter <;> intro
      apply isClosed_le continuous_const; fun_prop
    · apply IsClosed.inter
      · change IsClosed {w : MatrixSpace π A | ∀ ω c, ∑ j, w ω c j = volume.real (atom π c ω)}
        simp only [Set.ofPred_forall]
        repeat' apply isClosed_iInter <;> intro
        apply isClosed_eq _ continuous_const; fun_prop
      · change IsClosed {w : MatrixSpace π A | ∀ j i s a, score D π w j i s a ≤ score D π w j i s (j i s)}
        simp only [Set.ofPred_forall]
        repeat' apply isClosed_iInter <;> intro
        exact isClosed_le (cont ..) (cont ..)
  have compact : IsCompact (good D π) := by
    apply (isCompact_Icc (a := (0 : MatrixSpace π A)) (b := fun _ _ _ => (1 : ℝ))).of_isClosed_subset closed
    intro w hw
    refine ⟨hw.1,fun ω c j => ?_⟩
    calc
      w ω c j ≤ ∑ k, w ω c k := Finset.single_le_sum (fun k _ => hw.1 ω c k) (Finset.mem_univ j)
      _ = _ := hw.2.1 ω c
      _ ≤ 1 := by simpa using (measureReal_mono (μ := volume) (subset_univ (atom π c ω)))
  constructor
  · apply compact.image
    apply continuous_pi
    intro i
    unfold output
    exact (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun s _ => cont ..).sub continuous_const
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb hab
    refine ⟨a • w + b • v,⟨?_,?_,?_⟩,?_⟩
    · intro ω c j
      exact add_nonneg (mul_nonneg ha (hw.1 ..)) (mul_nonneg hb (hv.1 ..))
    · intro ω c
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,hw.2.1,hv.2.1,← add_mul,hab,one_mul]
    · intro j i s d
      rw [score_combo,score_combo]
      exact add_le_add (mul_le_mul_of_nonneg_left (hw.2.2 ..) ha) (mul_le_mul_of_nonneg_left (hv.2.2 ..) hb)
    · ext i
      simp only [output,Pi.add_apply,Pi.smul_apply,smul_eq_mul,score_combo,Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linear_combination (U D (π i)) * hab
