-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P31.lemma4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:28:42.956712+00:00
-- url     : https://prove2.me/submissions/24ae8b23-dd31-46ee-8605-d435841f27c8

import Definitions.hex_7f.hex_1e.Def_QAlgorithms_Papers_Independent_Intake100_P31

open QAlgorithms QAlgorithms.Papers.Independent.Intake100.P31

namespace HashDualLemma4

theorem wt_comp {n : ℕ} (x : BinaryBlock n) (σ : Equiv.Perm (Fin n)) :
    wt (fun i => x (σ i)) = wt x := by
  classical
  unfold wt
  exact Finset.card_equiv σ (fun i => by simp)

theorem zmod2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

theorem exists_perm {n : ℕ} (x y : BinaryBlock n) (h : wt x = wt y) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, y i = x (τ i) := by
  have hA : Fintype.card {i // y i ≠ 0} = Fintype.card {i // x i ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    unfold wt at h
    convert h.symm
  have hB : Fintype.card {i // ¬ y i ≠ 0} = Fintype.card {i // ¬ x i ≠ 0} := by
    rw [Fintype.card_subtype_compl (p := fun i => y i ≠ 0),
      Fintype.card_subtype_compl (p := fun i => x i ≠ 0), hA]
  obtain e := Fintype.equivOfCardEq hA
  obtain f := Fintype.equivOfCardEq hB
  refine ⟨Equiv.subtypeCongr e f, fun i => ?_⟩
  by_cases hi : y i ≠ 0
  · have : Equiv.subtypeCongr e f i = (e ⟨i, hi⟩ : Fin n) := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (p := fun j => y j ≠ 0) hi,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [this]
    rw [zmod2_eq_one hi, zmod2_eq_one (e ⟨i, hi⟩).2]
  · have : Equiv.subtypeCongr e f i = (f ⟨i, hi⟩ : Fin n) := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := fun j => y j ≠ 0) hi,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    rw [this]
    have := (f ⟨i, hi⟩).2
    push Not at hi this
    rw [hi, this]

theorem card_weight {n k : ℕ} :
    (Finset.univ.filter (fun x : BinaryBlock n => wt x = k)).card = n.choose k := by
  classical
  rw [show n.choose k = (Finset.univ : Finset (Fin n)).card.choose k by simp,
    ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun x => Finset.univ.filter (fun i => x i ≠ 0))
    (fun A i => if i ∈ A then 1 else 0) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hx]; unfold wt; convert rfl
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hA.2]; unfold wt
    congr 1
    ext i; by_cases hi : i ∈ A <;> simp [hi]
  · intro x _
    funext i
    by_cases hi : x i ≠ 0
    · simp [zmod2_eq_one hi]
    · push Not at hi; simp [hi]
  · intro A _
    ext i; by_cases hi : i ∈ A <;> simp [hi]

/-- number of permutations putting `x` into the code -/
noncomputable def cnt {n : ℕ} (C : BinaryLinearCode n) (x : BinaryBlock n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Equiv.Perm (Fin n) => x ∈ permCode C s)).card

theorem mem_permCode {n : ℕ} (C : BinaryLinearCode n) (s : Equiv.Perm (Fin n))
    (x : BinaryBlock n) : x ∈ permCode C s ↔ (fun i => x (s.symm i)) ∈ C := Iff.rfl

open Classical in
theorem cnt_eq_sum {n : ℕ} (C : BinaryLinearCode n) (x : BinaryBlock n) :
    cnt C x = ∑ s : Equiv.Perm (Fin n), if (fun i => x (s.symm i)) ∈ C then 1 else 0 := by
  classical
  unfold cnt
  rw [Finset.sum_boole, Nat.cast_id]
  rfl

theorem cnt_comp {n : ℕ} (C : BinaryLinearCode n) (x : BinaryBlock n)
    (τ : Equiv.Perm (Fin n)) : cnt C (fun i => x (τ i)) = cnt C x := by
  classical
  rw [cnt_eq_sum, cnt_eq_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ i, τ ((s * τ).symm i) = s.symm i := fun i => by
    simp [Equiv.Perm.mul_def]
  simp only [Equiv.coe_mulRight, h]

def permEquiv {n : ℕ} (s : Equiv.Perm (Fin n)) : BinaryBlock n ≃ BinaryBlock n where
  toFun x := fun i => x (s.symm i)
  invFun y := fun i => y (s i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

open Classical in
theorem sum_cnt {n k : ℕ} (C : BinaryLinearCode n) :
    ∑ x : BinaryBlock n, (if wt x = k then cnt C x else 0) =
      Nat.factorial n * codeWeightCount C k := by
  have h1 : ∀ s : Equiv.Perm (Fin n),
      ∑ x : BinaryBlock n, (if wt x = k ∧ (fun i => x (s.symm i)) ∈ C then 1 else 0) =
        codeWeightCount C k := by
    intro s
    unfold codeWeightCount
    rw [Finset.card_filter, ← Equiv.sum_comp (permEquiv s).symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hw : wt ((permEquiv s).symm y) = wt y := wt_comp y s
    have hy : (fun i => (permEquiv s).symm y (s.symm i)) = y := (permEquiv s).apply_symm_apply y
    rw [hw, hy]
    exact if_congr and_comm rfl rfl
  calc ∑ x : BinaryBlock n, (if wt x = k then cnt C x else 0)
      = ∑ x : BinaryBlock n, ∑ s : Equiv.Perm (Fin n),
          (if wt x = k ∧ (fun i => x (s.symm i)) ∈ C then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [cnt_eq_sum]
        by_cases hx : wt x = k <;> simp [hx]
    _ = ∑ s : Equiv.Perm (Fin n), ∑ x : BinaryBlock n,
          (if wt x = k ∧ (fun i => x (s.symm i)) ∈ C then 1 else 0) := Finset.sum_comm
    _ = Nat.factorial n * codeWeightCount C k := by
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          smul_eq_mul]

theorem cnt_mul {n k : ℕ} (C : BinaryLinearCode n) (x : BinaryBlock n) (hx : wt x = k) :
    n.choose k * cnt C x = Nat.factorial n * codeWeightCount C k := by
  classical
  rw [← sum_cnt C, ← card_weight, ← Finset.sum_filter, Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨τ, hτ⟩ := exists_perm x y (hx.trans hy.symm)
  rw [one_mul, show y = fun i => x (τ i) from funext hτ, cnt_comp]

end HashDualLemma4

open HashDualLemma4 in
theorem solution {n : ℕ} (hn : 0 < n) (C : BinaryLinearCode n) :
    UniversalAt (permCode C) (Module.finrank (ZMod 2) C) (spectrumParameter C) := by
  classical
  intro x hx
  have hk1 : 1 ≤ wt x := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    apply hx
    funext i
    by_contra hi
    unfold wt at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ i) hi
  have hkn : wt x ≤ n := by
    unfold wt
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hprob : seedProbability (fun s => x ∈ permCode C s) =
      (cnt C x : ℝ) / (Nat.factorial n : ℝ) := by
    unfold seedProbability avg
    rw [Finset.sum_boole, Fintype.card_perm, Fintype.card_fin, div_eq_inv_mul]
    congr 2
  have hchoose : (0 : ℝ) < (n.choose (wt x) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hfact : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hmul : (n.choose (wt x) : ℝ) * cnt C x = Nat.factorial n * codeWeightCount C (wt x) := by
    exact_mod_cast cnt_mul C x rfl
  have hval : seedProbability (fun s => x ∈ permCode C s) =
      weightParameter C (wt x) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) C : ℝ) - n) := by
    rw [hprob, weightParameter, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show ((n : ℝ) - Module.finrank (ZMod 2) C + (Module.finrank (ZMod 2) C - n)) = 0 by ring,
      Real.rpow_zero, mul_one, div_eq_div_iff hfact.ne' hchoose.ne']
    linarith
  rw [hval]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
  have hn0 : n ≠ 0 := hn.ne'
  rw [spectrumParameter, dif_neg hn0]
  have hmem : wt x - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have := Finset.le_sup' (fun k => weightParameter C (k + 1)) hmem
  rwa [Nat.sub_add_cancel hk1] at this
