-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.node_valid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:13:01.332451+00:00
-- url     : https://prove2.me/submissions/a8d95987-25c1-4ffc-844a-cc2d6731082c

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal

namespace BramsonQueueing.Classical
noncomputable section
attribute [local instance] Classical.propDecidable

theorem PFnv_tsum_ite {C : Type*} (D : Station C) (L : List (C × ℕ × ℕ)) (c : ℝ≥0∞) :
    ∑' y : D.State, (if y.val = L then c else 0) =
      if (∀ a ∈ L, D.jobValid a) then c else 0 := by
  by_cases hv : ∀ a ∈ L, D.jobValid a
  · rw [if_pos hv]
    refine (tsum_eq_single (f := fun y : D.State => if y.val = L then c else 0)
      (show D.State from ⟨L, hv⟩) ?_).trans ?_
    · intro y hy
      show (if y.val = L then c else 0) = 0
      rw [if_neg]
      intro h; exact hy (Subtype.ext h)
    · show (if L = L then c else 0) = c
      simp
  · rw [if_neg hv]
    refine ENNReal.tsum_eq_zero.2 fun y => ?_
    rw [if_neg]
    intro h; exact hv (h ▸ y.property)

theorem PFnv_tsum_le {C : Type*} (D : Station C) (f : D.State → ℝ≥0∞)
    (L : List (C × ℕ × ℕ)) (c : ℝ≥0∞)
    (h0 : ∀ y : D.State, y.val ≠ L → f y = 0) (hc : ∀ y, f y ≤ c) : ∑' y, f y ≤ c := by
  by_cases hv : ∃ y : D.State, y.val = L
  · obtain ⟨y0, hy0⟩ := hv
    rw [tsum_eq_single y0 (fun y hy => h0 y (fun h => hy (Subtype.ext (h.trans hy0.symm))))]
    exact hc y0
  · push Not at hv
    rw [ENNReal.tsum_eq_zero.2 fun y => h0 y (hv y)]
    exact bot_le

theorem PFnv_count_perm {C : Type*} (l l' : List (C × ℕ × ℕ)) (h : l.Perm l') (k : C) :
    (l.filter (fun a => decide (a.1 = k))).length = (l'.filter (fun a => decide (a.1 = k))).length :=
  (h.filter _).length_eq

theorem PFnv_insertAt_perm {A : Type*} (x : List A) (i : ℕ) (a : A) :
    (insertAt x i a).Perm (a :: x) := by
  unfold insertAt
  have : x.take i ++ [a] ++ x.drop i = x.take i ++ a :: x.drop i := by simp
  rw [this]
  refine List.perm_middle.trans ?_
  simp

theorem PFnv_eraseIdx_perm {A : Type*} (x : List A) (i : ℕ) (hi : i < x.length) :
    x.Perm (x[i] :: x.eraseIdx i) := by
  rw [List.eraseIdx_eq_take_drop_succ]
  conv_lhs => rw [← List.take_append_drop i x, List.drop_eq_getElem_cons hi]
  exact List.perm_middle

theorem PFnv_count_cons {C : Type*} (a : C × ℕ × ℕ) (x : List (C × ℕ × ℕ)) (l : C) :
    ((a :: x).filter (fun b => decide (b.1 = l))).length =
      increment (fun k => (x.filter (fun b => decide (b.1 = k))).length) a.1 l := by
  unfold increment
  by_cases h : a.1 = l
  · subst h; simp
  · rw [if_neg (Ne.symm h)]; simp [h]

theorem PFnv_main {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid) :
    D.node.Valid := by
  obtain ⟨_, _, hbeta, _, _, _, hcls⟩ := hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro k x
    simp only [Station.node]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    have hsw : ∀ s, ∑' y : D.State, ∑ i ∈ Finset.range (x.val.length + 1),
        (if y.val = insertAt x.val i (k, s, s) then (D.beta (i+1) (x.val.length+1) : ℝ≥0∞) else 0)
        = ∑ i ∈ Finset.range (x.val.length + 1),
          (if (∀ a ∈ insertAt x.val i (k, s, s), D.jobValid a)
            then (D.beta (i+1) (x.val.length+1) : ℝ≥0∞) else 0) := by
      intro s
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_congr rfl fun i _ => PFnv_tsum_ite D _ _
    simp only [hsw]
    by_cases hk : k ∈ D.classes
    · rw [if_pos hk]
      obtain ⟨hp0, hp1, _, _⟩ := hcls k hk
      rw [← hp1]
      refine tsum_congr fun s => ?_
      by_cases hps : D.prob k s = 0
      · simp [hps]
      have hpos : 0 < D.prob k s := pos_iff_ne_zero.2 hps
      have hs : s ≠ 0 := by rintro rfl; exact hps hp0
      have hval : ∀ i, ∀ a ∈ insertAt x.val i (k, s, s), D.jobValid a := by
        intro i a ha
        rcases List.mem_cons.1 ((PFnv_insertAt_perm x.val i (k, s, s)).mem_iff.1 ha) with h | h
        · subst h
          exact ⟨hk, hpos, Nat.one_le_iff_ne_zero.2 hs, le_rfl⟩
        · exact x.property a h
      rw [Finset.sum_congr rfl fun i _ => if_pos (hval i)]
      have : ∑ i ∈ Finset.range (x.val.length + 1), (D.beta (i+1) (x.val.length+1) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_finset_sum, hbeta _ (Nat.succ_pos _)]; simp
      rw [this, mul_one]
    · rw [if_neg hk]
      refine ENNReal.tsum_eq_zero.2 fun s => ?_
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      rw [if_neg]
      intro h
      exact hk (h (k, s, s) ((PFnv_insertAt_perm x.val i (k, s, s)).mem_iff.2
        List.mem_cons_self)).1
  · 
    intro k x y hpos
    have : ∃ s, ∃ i, y.val = insertAt x.val i (k, s, s) := by
      by_contra hne
      push Not at hne
      apply (lt_irrefl (0 : ℝ≥0∞))
      convert hpos using 1
      simp only [Station.node]
      symm
      refine ENNReal.tsum_eq_zero.2 fun s => ?_
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      rw [if_neg (hne s i)]
    obtain ⟨s, i, hy⟩ := this
    funext l
    simp only [Station.node]
    rw [hy, PFnv_count_perm _ _ (PFnv_insertAt_perm x.val i (k, s, s)) l, PFnv_count_cons]
  · 
    intro k x y hpos
    have : ∃ i : Fin x.val.length, (x.val.get i).1 = k ∧ (x.val.get i).2.2 = 1 ∧
        y.val = x.val.eraseIdx i := by
      by_contra hne
      push Not at hne
      apply (lt_irrefl (0 : ℝ≥0∞))
      convert hpos using 1
      simp only [Station.node]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      exact hne i h1 h2 h3
    obtain ⟨i, h1, _, h3⟩ := this
    have hmem : x.val.get i ∈ x.val := List.get_mem _ _
    refine ⟨h1 ▸ (x.property _ hmem).1, ?_⟩
    funext l
    simp only [Station.node]
    have hp := PFnv_eraseIdx_perm x.val i i.isLt
    rw [PFnv_count_perm _ _ hp l, PFnv_count_cons, ← h3]
    simp only [List.get_eq_getElem] at h1
    rw [h1]
  · 
    intro x y hpos
    have : ∃ i : Fin x.val.length, 1 < (x.val.get i).2.2 ∧
        y.val = x.val.set i ((x.val.get i).1, (x.val.get i).2.1, (x.val.get i).2.2 - 1) := by
      by_contra hne
      push Not at hne
      apply (lt_irrefl (0 : ℝ≥0∞))
      convert hpos using 1
      simp only [Station.node]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hne i h1 h2
    obtain ⟨i, _, h2⟩ := this
    funext l
    simp only [Station.node]
    rw [h2]
    simp only [← List.countP_eq_length_filter]
    rw [List.countP_set i.isLt]
    simp only [List.get_eq_getElem]
    by_cases h : x.val[(i : ℕ)].1 = l
    · have : 0 < List.countP (fun a => decide (a.1 = l)) x.val :=
        List.countP_pos_iff.2 ⟨_, List.getElem_mem _, by simpa using h⟩
      simp only [h, decide_true, if_true]
      omega
    · simp [h]
  · 
    intro x
    simp only [Station.node]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := congrArg (fun L => L[(i : ℕ)]?) h2
    simp only [List.getElem?_set_self i.isLt, List.getElem?_eq_getElem i.isLt] at this
    have h3 := congrArg (fun a => a.2.2) (Option.some.inj this)
    simp only [List.get_eq_getElem] at h1 h3
    omega
  · 
    intro x
    have hfin : ∀ i : Fin x.val.length,
        (D.delta (i.val+1) x.val.length : ℝ≥0∞) * (D.phi x.val.length : ℝ≥0∞) /
          D.meanStage (x.val.get i).1 (x.val.get i).2.1 ≠ ⊤ := by
      intro i
      have hv := x.property _ (List.get_mem x.val i)
      obtain ⟨_, _, hms, _⟩ := hcls _ hv.1
      have := hms _ hv.2.1
      exact ENNReal.div_ne_top (by simp [ENNReal.mul_ne_top]) this.ne'
    have hrem : ∀ k, ∑' y, D.node.remove k x y ≠ ⊤ := by
      intro k
      simp only [Station.node]
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top (hfin i) ?_
      refine PFnv_tsum_le D _ (x.val.eraseIdx i) _ (fun y hy => ?_) (fun y => ?_)
      · rw [if_neg]; rintro ⟨_, _, h⟩; exact hy h
      · split_ifs <;> simp
    have hint : ∑' y, D.node.internal x y ≠ ⊤ := by
      simp only [Station.node]
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top (hfin i) ?_
      refine PFnv_tsum_le D _ (x.val.set i ((x.val.get i).1, (x.val.get i).2.1, (x.val.get i).2.2 - 1))
        _ (fun y hy => ?_) (fun y => ?_)
      · rw [if_neg]; rintro ⟨_, h⟩; exact hy h
      · split_ifs <;> simp
    exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => hrem k, hint⟩
  · 
    intro x k hk
    simp only [Station.node]
    rw [← List.countP_eq_length_filter, List.countP_eq_zero]
    intro a ha h
    simp only [decide_eq_true_eq] at h
    exact hk (h ▸ (x.property a ha).1)

end
end BramsonQueueing.Classical

open BramsonQueueing.Classical

theorem solution {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid) :
    D.node.Valid := PFnv_main D hD
