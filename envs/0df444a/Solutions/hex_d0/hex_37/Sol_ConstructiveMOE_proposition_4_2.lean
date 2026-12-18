-- Prove2me | solution 1 for ConstructiveMOE.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:59:27.553482+00:00
-- url     : https://prove2.me/submissions/a5b9c27e-3290-4c04-8b68-f196b4b6416c

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace ConstructiveMOE

noncomputable section

section GroupFacts

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] [Fintype Γ]

private lemma lamG_mul (g h : Γ) : lamG g * lamG h = lamG (g * h) := by
  ext x y
  simp only [lamG, mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (h * y)]
  · by_cases hx : x = g * (h * y)
    · simp [hx, mul_assoc]
    · simp [hx, ← mul_assoc]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private lemma lamG_one : lamG (1 : Γ) = 1 := by
  ext x y
  simp [lamG, one_apply]

private lemma lamG_apply (g x y : Γ) : lamG g x y = if x = g * y then 1 else 0 := rfl

private lemma lamG_conjTranspose (g : Γ) : (lamG g)ᴴ = lamG g⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, lamG_apply]
  by_cases h : y = g * x
  · rw [if_pos h, if_pos (by rw [h, inv_mul_cancel_left])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', mul_inv_cancel_left])), star_zero]

private lemma lamG_mem_unitary (g : Γ) : lamG g ∈ unitary (Matrix Γ Γ ℂ) := by
  rw [Unitary.mem_iff]
  constructor
  · show (lamG g)ᴴ * lamG g = 1
    rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]
  · show lamG g * (lamG g)ᴴ = 1
    rw [lamG_conjTranspose, lamG_mul, mul_inv_cancel, lamG_one]

end GroupFacts

section TAfacts

variable (k m : ℕ) [NeZero k]

private lemma UU_norm_le (i j : Fin k) : ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ 1 := by
  have h1 : (Ugen k m i)ᴴ * Ugen k m j ∈ unitary (Matrix (SLmod k m) (SLmod k m) ℂ) := by
    refine Submonoid.mul_mem _ ?_ (lamG_mem_unitary _)
    have := lamG_mem_unitary (aMod k m i)
    exact Unitary.star_mem this
  rw [CStarRing.norm_of_mem_unitary h1]

private lemma TA_sub (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A - B) = TA k m A - TA k m B := by
  unfold TA
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [sub_smul]

private lemma TA_smul (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) : TA k m (c • A) = c • TA k m A := by
  unfold TA
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [smul_smul]

private lemma TA_add (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A + B) = TA k m A + TA k m B := by
  have := TA_sub k m (A + B) B
  rw [add_sub_cancel_right] at this
  rw [this]; abel

private lemma TA_hermitian (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    (TA k m A).IsHermitian := by
  unfold TA IsHermitian
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    have := congrFun (congrFun hA i) j
    simp only [conjTranspose_apply] at this
    rw [← this]

private lemma TA_norm_le (A : Matrix (Fin k) (Fin k) ℂ) : ‖TA k m A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  unfold TA
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  split_ifs
  · simp
  · rw [norm_smul]
    calc ‖A i j‖ * ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ ‖A i j‖ * 1 :=
          mul_le_mul_of_nonneg_left (UU_norm_le k m i j) (norm_nonneg _)
      _ = ‖A i j‖ := mul_one _

end TAfacts

section NetFacts

variable {k : ℕ} [NeZero k]

private lemma ER_hermitian (a b : Fin k) : (ER a b).IsHermitian := by
  unfold ER IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm]

private lemma EI_hermitian (a b : Fin k) : (EI a b).IsHermitian := by
  unfold EI IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

private lemma Aq_hermitian (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q).IsHermitian := by
  unfold Aq IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, (ER_hermitian _ _).eq,
    (EI_hermitian _ _).eq]
  simp [star_intCast]

private lemma Aq_diag (q : Pairs (Fin k) → ℤ × ℤ) (i : Fin k) : Aq q i i = 0 := by
  unfold Aq
  rw [Matrix.smul_apply]
  convert smul_zero _
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, ER, EI, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h1 : p.1.1 = i
  · have h2 : ¬ p.1.2 = i := fun h => hne (h1.trans h.symm)
    simp [h1, h2]
  · simp [h1]

end NetFacts

section DampFacts

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma X_hermitian (q : Pairs (Fin k) → ℤ × ℤ) :
    ((L : ℂ)⁻¹ • TA k m (Aq q)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, (TA_hermitian k m _ (Aq_hermitian q)).eq]
  simp [Complex.conj_ofReal]

private lemma pow_even_psd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) (m : ℕ) : (X ^ (2 * m)).PosSemidef := by
  rw [pow_mul', sq]
  have h := posSemidef_conjTranspose_mul_self (X ^ m)
  rwa [conjTranspose_pow, hX.eq] at h

private lemma R_psd : (Rdamp k m η L).PosSemidef := by
  unfold Rdamp
  exact Matrix.posSemidef_sum _ (fun q _ => pow_even_psd _ (X_hermitian k m L q) m)

private lemma onePlusR_posDef : (1 + Rdamp k m η L).PosDef :=
  Matrix.PosDef.add_posSemidef Matrix.PosDef.one (R_psd k m η L)

private lemma F_posDef : (Fdamp k m η L).PosDef := (onePlusR_posDef k m η L).inv

private lemma F_herm : (Fdamp k m η L).IsHermitian := (F_posDef k m η L).isHermitian

private lemma F_mul : Fdamp k m η L * (1 + Rdamp k m η L) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma mul_F : (1 + Rdamp k m η L) * Fdamp k m η L = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma one_sub_F : 1 - Fdamp k m η L =
    Fdamp k m η L * (Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e1 : F * (R + R * R) * F = F * R * ((1 + R) * F) := by noncomm_ring
  rw [e1, h2, mul_one]
  have e2 : 1 - F = F * (1 + R) - F := by rw [h1]
  rw [e2]; noncomm_ring

private lemma one_sub_F_psd : (1 - Fdamp k m η L).PosSemidef := by
  rw [one_sub_F]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have := (hR.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma F_le_one : Fdamp k m η L ≤ 1 := by
  rw [Matrix.le_iff]; exact one_sub_F_psd k m η L

private lemma F_nonneg : 0 ≤ Fdamp k m η L := by
  rw [Matrix.nonneg_iff_posSemidef]; exact (F_posDef k m η L).posSemidef

end DampFacts

section CStar

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma real_ineq (t : ℝ) (m : ℕ) (hm : 1 ≤ m) : |t| ≤ 1 + t ^ (2 * m) := by
  have h2 : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
  by_cases ht : |t| ≤ 1
  · linarith
  · push_neg at ht
    have h3 : t ^ 2 ≤ t ^ (2 * m) := by
      rw [pow_mul]
      have : 1 ≤ t ^ 2 := by nlinarith [abs_mul_abs_self t, sq_abs t]
      exact le_self_pow₀ this (by omega)
    have h4 : |t| ≤ t ^ 2 := by
      rw [← sq_abs]; nlinarith
    linarith

private lemma self_le_one_add_pow (S : Matrix n n ℂ) (hS : IsSelfAdjoint S) (m : ℕ) (hm : 1 ≤ m) :
    S ≤ 1 + S ^ (2 * m) ∧ -S ≤ 1 + S ^ (2 * m) := by
  have e1 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S = 1 + S ^ (2 * m) - S := by
    rw [cfc_sub (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t) S,
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have e2 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S = 1 + S ^ (2 * m) + S := by
    rw [cfc_add S (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t),
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have h1 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := le_abs_self t; linarith)
  have h2 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := neg_abs_le t; linarith)
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · exact sub_nonneg.mp h1
  · rw [← sub_nonneg, sub_neg_eq_add]; exact h2

private lemma norm_le_of_bounds (X : Matrix n n ℂ) (hX : IsSelfAdjoint X) (c : ℝ)
    (h1 : X ≤ (c : ℂ) • 1) (h2 : -X ≤ (c : ℂ) • 1) : ‖X‖ ≤ c := by
  have e : ∀ r : ℝ, algebraMap ℝ (Matrix n n ℂ) r = (r : ℂ) • 1 := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    rw [← Complex.coe_smul]
  have h1' : X ≤ algebraMap ℝ (Matrix n n ℂ) c := by rw [e]; exact h1
  have h2' : algebraMap ℝ (Matrix n n ℂ) (-c) ≤ X := by
    rw [e]; push_cast
    rw [neg_smul]; exact neg_le.mp h2
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := X) hX with h | h
  · exact (le_algebraMap_iff_spectrum_le (ha := hX)).mp h1' _ h
  · have := (algebraMap_le_iff_le_spectrum (ha := hX)).mp h2' _ h
    linarith

end CStar

section FTF

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma FTF_norm_le (hL : 0 < L) (hm : 1 ≤ m) (q : Pairs (Fin k) → ℤ × ℤ)
    (hq : q ∈ qBox (Fin k) η) :
    ‖Fdamp k m η L * TA k m (Aq q) * Fdamp k m η L‖ ≤ L := by
  set F := Fdamp k m η L with hFdef
  set R := Rdamp k m η L with hRdef
  set S : Matrix (SLmod k m) (SLmod k m) ℂ := (L : ℂ)⁻¹ • TA k m (Aq q) with hSdef
  have hS : IsSelfAdjoint S := X_hermitian k m L q
  obtain ⟨hS1, hS2⟩ := self_le_one_add_pow S hS m hm
  have hSR : S ^ (2 * m) ≤ R := by
    rw [Matrix.le_iff, hRdef, Rdamp, ← Finset.add_sum_erase _ _ hq, add_sub_cancel_left]
    exact Matrix.posSemidef_sum _ (fun q' _ => pow_even_psd _ (X_hermitian k m L q') m)
  have hS1' : S ≤ 1 + R := hS1.trans (add_le_add le_rfl hSR)
  have hS2' : -S ≤ 1 + R := hS2.trans (add_le_add le_rfl hSR)
  have hFstar : star F = F := (F_herm k m η L).eq
  have hFRF : F * (1 + R) * F = F := by rw [hFdef, hRdef, F_mul, one_mul]
  have hc1 := star_left_conjugate_le_conjugate hS1' F
  have hc2 := star_left_conjugate_le_conjugate hS2' F
  rw [hFstar, hFRF] at hc1 hc2
  have hF1 := F_le_one k m η L
  have hX : IsSelfAdjoint (F * S * F) := by
    have := IsSelfAdjoint.conjugate hS F
    rw [hFstar] at this
    simpa [mul_assoc] using this
  have hb : ‖F * S * F‖ ≤ 1 := by
    apply norm_le_of_bounds _ hX 1
    · simpa using hc1.trans hF1
    · have : -(F * S * F) = F * -S * F := by noncomm_ring
      rw [this]; simpa using hc2.trans hF1
  have hT : TA k m (Aq q) = (L : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_smul]
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc L * ‖F * S * F‖ ≤ L * 1 := mul_le_mul_of_nonneg_left hb hL.le
    _ = L := mul_one L

end FTF

section Sup

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma hsNorm_smul (c : ℝ) (hc : 0 ≤ c) (B : Matrix (Fin k) (Fin k) ℂ) :
    hsNorm ((c : ℂ) • B) = c * hsNorm B := by
  unfold hsNorm
  have : ∀ i j, ‖((c : ℂ) • B) i j‖ ^ 2 = c ^ 2 * ‖B i j‖ ^ 2 := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  simp_rw [this, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma hsNorm_eq_zero (B : Matrix (Fin k) (Fin k) ℂ) (h : hsNorm B = 0) : B = 0 := by
  unfold hsNorm at h
  have h0 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by positivity
    rwa [Real.sqrt_eq_zero hnn] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h1 j (Finset.mem_univ _)
  simpa using h2

private lemma entry_le_hs (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) : ‖A i j‖ ≤ hsNorm A := by
  unfold hsNorm
  apply Real.le_sqrt_of_sq_le
  calc ‖A i j‖ ^ 2 ≤ ∑ j', ‖A i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)

private lemma F_norm_le_one : ‖Fdamp k m η L‖ ≤ 1 := by
  have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (F_nonneg k m η L) (F_le_one k m η L)
  rwa [norm_one] at this

private def Sset : Set ℝ :=
  {x | ∃ A : Matrix (Fin k) (Fin k) ℂ, InSF A ∧ x = ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖}

private lemma FTF_le_TA (A : Matrix (Fin k) (Fin k) ℂ) :
    ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖ ≤ ‖TA k m A‖ := by
  have hF := F_norm_le_one k m η L
  calc ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖
      ≤ ‖Fdamp k m η L‖ * ‖TA k m A‖ * ‖Fdamp k m η L‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖TA k m A‖ * 1 := by gcongr
    _ = ‖TA k m A‖ := by ring

private lemma Sset_bdd : BddAbove (Sset k m η L) := by
  refine ⟨(k : ℝ) ^ 2, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  refine (FTF_le_TA k m η L A).trans ((TA_norm_le k m A).trans ?_)
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 : ℝ) := by
        gcongr with i _ j _
        exact (entry_le_hs k A i j).trans hA.2.1.le
    _ = (k : ℝ) ^ 2 := by simp; ring

private lemma Sset_nonneg : 0 ≤ sSup (Sset k m η L) :=
  Real.sSup_nonneg (fun x ⟨A, _, hx⟩ => hx ▸ norm_nonneg _)

private lemma FTF_HZ_le (B : Matrix (Fin k) (Fin k) ℂ) (hB : B.IsHermitian) (hd : ∀ i, B i i = 0) :
    ‖Fdamp k m η L * TA k m B * Fdamp k m η L‖ ≤ hsNorm B * sSup (Sset k m η L) := by
  by_cases h0 : hsNorm B = 0
  · have hB0 := hsNorm_eq_zero k B h0
    subst hB0
    have : TA k m (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      have := TA_smul k m 0 (0 : Matrix (Fin k) (Fin k) ℂ)
      simpa using this
    rw [this, h0]; simp
  · have hc : 0 < hsNorm B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    set c := hsNorm B with hcdef
    set B' := ((c⁻¹ : ℝ) : ℂ) • B with hB'
    have hB'SF : InSF B' := by
      refine ⟨?_, ?_, ?_⟩
      · unfold IsHermitian
        rw [hB', conjTranspose_smul, hB.eq]
        simp [Complex.conj_ofReal]
      · rw [hB', hsNorm_smul k (c⁻¹) (inv_nonneg.mpr hc.le), ← hcdef, inv_mul_cancel₀ hc.ne']
      · intro i; rw [hB', Matrix.smul_apply, hd i, smul_zero]
    have hle : ‖Fdamp k m η L * TA k m B' * Fdamp k m η L‖ ≤ sSup (Sset k m η L) :=
      le_csSup (Sset_bdd k m η L) ⟨B', hB'SF, rfl⟩
    have hBB : B = ((c : ℝ) : ℂ) • B' := by
      rw [hB', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [hBB, TA_smul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hle hc.le

private lemma Sset_le (hL : 0 < L) (hm : 1 ≤ m) (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε) :
    sSup (Sset k m η L) ≤ L / (1 - ε) := by
  have h1ε : 0 < 1 - ε := by linarith
  set s := sSup (Sset k m η L) with hs
  have hs0 := Sset_nonneg k m η L
  by_cases hε0 : ε < 0
  · -- no element of S_F can exist
    have hempty : Sset k m η L = ∅ := by
      ext x
      simp only [Sset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨A, hA, -⟩
      obtain ⟨q, _, hq⟩ := hnet A hA
      have := Real.sqrt_nonneg (∑ i, ∑ j, ‖(A - Aq q) i j‖ ^ 2)
      unfold hsNorm at hq
      linarith
    rw [hs, hempty, Real.sSup_empty]
    positivity
  push_neg at hε0
  have key : s ≤ L + ε * s := by
    apply Real.sSup_le _ (by positivity)
    rintro x ⟨A, hA, rfl⟩
    obtain ⟨q, hq, hdist⟩ := hnet A hA
    have hBh : (A - Aq q).IsHermitian := hA.1.sub (Aq_hermitian q)
    have hBd : ∀ i, (A - Aq q) i i = 0 := by
      intro i; rw [Matrix.sub_apply, hA.2.2 i, Aq_diag q i, sub_zero]
    have hsplit : TA k m A = TA k m (Aq q) + TA k m (A - Aq q) := by
      rw [TA_sub]; abel
    rw [hsplit, Matrix.mul_add, Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have h1 := FTF_norm_le k m η L hL hm q hq
    have h2 := FTF_HZ_le k m η L (A - Aq q) hBh hBd
    have h3 : hsNorm (A - Aq q) * s ≤ ε * s := mul_le_mul_of_nonneg_right hdist hs0
    linarith
  rw [le_div_iff₀ h1ε]
  linarith

end Sup

section Channel

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma Phi_apply (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (s t : Fin k) : Phi k m η L ρ s t =
    (k : ℂ)⁻¹ * (Ugen k m s * Fdamp k m η L * ρ * Fdamp k m η L * (Ugen k m t)ᴴ).trace +
      if s = t then (k : ℂ)⁻¹ * ((1 - Fdamp k m η L * Fdamp k m η L) * ρ).trace else 0 := by
  simp [Phi, dampedChannel, Fintype.card_fin]

private lemma U_left (s : Fin k) : (Ugen k m s)ᴴ * Ugen k m s = 1 := by
  unfold Ugen; rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]

private lemma trace_UXU (s : Fin k) (X : Matrix (SLmod k m) (SLmod k m) ℂ) :
    (Ugen k m s * X * (Ugen k m s)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, U_left, one_mul]

private lemma Phi_diag (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.trace = 1) (s : Fin k) :
    Phi k m η L ρ s s = (k : ℂ)⁻¹ := by
  rw [Phi_apply, if_pos rfl]
  set F := Fdamp k m η L
  have h1 : (Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ).trace = (F * F * ρ).trace := by
    rw [show Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ = Ugen k m s * (F * ρ * F) * (Ugen k m s)ᴴ by
      simp only [mul_assoc], trace_UXU, Matrix.trace_mul_cycle]
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ]
  ring

private lemma one_sub_FF : 1 - Fdamp k m η L * Fdamp k m η L =
    Fdamp k m η L * (2 • Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e : F * (2 • R + R * R) * F = F * (1 + R) * ((1 + R) * F) - F * F := by
    simp only [two_nsmul]; noncomm_ring
  rw [e, h1, h2, one_mul]

private lemma one_sub_FF_psd : (1 - Fdamp k m η L * Fdamp k m η L).PosSemidef := by
  rw [one_sub_FF]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have h2R : (2 • Rdamp k m η L).PosSemidef := by
    rw [two_nsmul]; exact hR.add hR
  have := (h2R.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma psd_factor (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    ∃ B : Matrix (SLmod k m) (SLmod k m) ℂ, ρ = Bᴴ * B := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

private lemma trace_psd_mul_nonneg (ρ Y : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (ρ * Y).trace.re := by
  obtain ⟨B, rfl⟩ := psd_factor k m ρ hρ
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by
    rw [Matrix.trace_mul_cycle B Y Bᴴ]
  rw [h]
  have hp : (B * Y * Bᴴ).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Bᴴ
    rwa [conjTranspose_conjTranspose] at this
  have := hp.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

private lemma Phi_psd (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    (Phi k m η L ρ).PosSemidef := by
  set F := Fdamp k m η L with hF
  obtain ⟨B, hB⟩ := psd_factor k m ρ hρ
  set W : Fin k → Matrix (SLmod k m) (SLmod k m) ℂ := fun s => Ugen k m s * F * Bᴴ with hW
  set M : Matrix (SLmod k m × SLmod k m) (Fin k) ℂ := fun z s => W s z.1 z.2 with hM
  set c : ℂ := (k : ℂ)⁻¹ * ((1 - F * F) * ρ).trace with hc
  have hFh : Fᴴ = F := (F_herm k m η L).eq
  have hΛ : ∀ s t, (Ugen k m s * F * ρ * F * (Ugen k m t)ᴴ).trace = (Mᴴ * M) t s := by
    intro s t
    rw [hB]
    have e1 : (Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ).trace = ((W t)ᴴ * W s).trace := by
      rw [hW]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hFh]
      rw [show Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ =
        (Ugen k m s * F * Bᴴ) * (B * F * (Ugen k m t)ᴴ) by simp only [mul_assoc],
        Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e1, Matrix.trace, mul_apply]
    simp only [diag_apply, mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdecomp : Phi k m η L ρ = (k : ℂ)⁻¹ • (Mᴴ * M)ᵀ + c • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext s t
    rw [Phi_apply, hΛ s t]
    simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, one_apply, hc]
    split_ifs <;> ring
  rw [hdecomp]
  have hk0 : (0 : ℂ) ≤ (k : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc]
    have ht := trace_psd_mul_nonneg k m ρ (1 - F * F) hρ (one_sub_FF_psd k m η L)
    rw [Matrix.trace_mul_comm] at ht
    have him : ((1 - F * F) * ρ).trace.im = 0 := by
      have hH : ((1 - F * F) * ρ).trace = star ((1 - F * F) * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.1.eq, (one_sub_FF_psd k m η L).1.eq,
          Matrix.trace_mul_comm]
      have := congrArg Complex.im hH
      simp at this
      linarith
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    apply mul_nonneg (Complex.zero_le_real.mpr (by positivity))
    rw [Complex.nonneg_iff]
    exact ⟨ht, him.symm⟩
  exact ((posSemidef_conjTranspose_mul_self M).transpose.smul hk0).add (PosSemidef.one.smul hc0)

private lemma trace_le_norm (ρ X : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hX : IsSelfAdjoint X) : (ρ * X).trace.re ≤ ‖X‖ := by
  have h1 : X ≤ algebraMap ℝ (Matrix (SLmod k m) (SLmod k m) ℂ) ‖X‖ := hX.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 := trace_psd_mul_nonneg k m ρ _ hρ h1
  rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, htr] at h2
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at h2
  linarith

private lemma key_identity (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (ρ * (Fdamp k m η L * TA k m (Phi k m η L ρ - (k : ℂ)⁻¹ • 1) * Fdamp k m η L)).trace =
      (k : ℂ) * ∑ a, ∑ b, (((‖(Phi k m η L ρ - (k : ℂ)⁻¹ • 1) a b‖ ^ 2 : ℝ)) : ℂ) := by
  set σ := Phi k m η L ρ with hσdef
  set D : Matrix (Fin k) (Fin k) ℂ := σ - (k : ℂ)⁻¹ • 1 with hDdef
  set F := Fdamp k m η L with hF
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hσH : σ.IsHermitian := (Phi_psd k m η L ρ hρ).1
  have hDH : ∀ a b, D b a = star (D a b) := by
    intro a b
    have := congrFun (congrFun hσH b) a
    simp only [conjTranspose_apply] at this
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    rw [← this]
    by_cases h : a = b
    · subst h; simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hDoff : ∀ a b, a ≠ b → (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace = (k : ℂ) * D a b := by
    intro a b hab
    have hσab : σ a b = (k : ℂ)⁻¹ * (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace := by
      rw [hσdef, Phi_apply, if_neg hab, add_zero]
    have hDab : D a b = σ a b := by simp [hDdef, hab]
    rw [hDab, hσab]
    field_simp
  have hDdiag : ∀ a, D a a = 0 := by
    intro a
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, if_true, smul_eq_mul, mul_one,
      hσdef, Phi_diag k m η L ρ htr a, sub_self]
  unfold TA
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hDdiag]
    simp
  · rw [if_neg hab, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have e : (ρ * (F * ((Ugen k m a)ᴴ * Ugen k m b) * F)).trace =
        (Ugen k m b * F * ρ * F * (Ugen k m a)ᴴ).trace := by
      rw [Matrix.trace_mul_comm ρ, Matrix.trace_mul_comm (Ugen k m b * F * ρ * F) (Ugen k m a)ᴴ]
      rw [show (Ugen k m a)ᴴ * (Ugen k m b * F * ρ * F) = ((Ugen k m a)ᴴ * Ugen k m b * F * ρ) * F by
        simp only [mul_assoc], Matrix.trace_mul_comm _ F]
      simp only [mul_assoc]
    rw [e, hDoff b a (Ne.symm hab), hDH a b]
    rw [show (((‖D a b‖ ^ 2 : ℝ)) : ℂ) = D a b * star (D a b) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; try push_cast; try ring]
    ring

end Channel

section Entropy

variable {k : ℕ} [NeZero k]

private lemma log_rpow_self (x : ℝ) (hx : 0 ≤ x) : Real.log (x ^ x) = x * Real.log x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.log_rpow h x
  · subst h; simp

private lemma rpow_self_pos (x : ℝ) (hx : 0 ≤ x) : 0 < x ^ x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.rpow_pos_of_pos h x
  · subst h; simp

private lemma entropy_lb (σ : Matrix (Fin k) (Fin k) ℂ) (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    - Real.log (∑ i, ∑ j, ‖σ i j‖ ^ 2) ≤ vonNeumann σ := by
  have hH := hσ.1
  set lam := hH.eigenvalues with hlam
  have hspec : spec σ = (Finset.univ : Finset (Fin k)).val.map lam := by
    unfold spec
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.map_congr rfl (fun i _ => ?_)
    simp [hlam]
  have hvN : vonNeumann σ = ∑ i, Real.negMulLog (lam i) := by
    unfold vonNeumann
    rw [hspec, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have h0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have h1 : ∑ i, lam i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlam]; push_cast; rfl
    exact_mod_cast h'
  have h2 : ∑ i, lam i * lam i = ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
    -- trace (σ * σ) computed two ways
    have hA : (σ * σ).trace = ∑ i, ∑ j, (((‖σ i j‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Matrix.trace]
      simp only [diag_apply, mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have := congrFun (congrFun hH j) i
      simp only [conjTranspose_apply] at this
      rw [← this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      try push_cast
      try ring
    have hB : (σ * σ).trace = ∑ i, ((lam i * lam i : ℝ) : ℂ) := by
      have hst := hH.spectral_theorem
      set U := hH.eigenvectorUnitary
      rw [hst, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, ← mul_assoc,
        Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
      simp [hlam]
    have := hA.symm.trans hB
    have h' : ((∑ i, ∑ j, ‖σ i j‖ ^ 2 : ℝ) : ℂ) = ((∑ i, lam i * lam i : ℝ) : ℂ) := by
      exact_mod_cast this
    exact_mod_cast h'.symm
  -- weighted AM-GM
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ lam lam (fun i _ => h0 i) h1
    (fun i _ => h0 i)
  have hpos : 0 < ∏ i, lam i ^ lam i := Finset.prod_pos (fun i _ => rpow_self_pos _ (h0 i))
  have hlog := Real.log_le_log hpos hamgm
  rw [Real.log_prod (fun i _ => (rpow_self_pos _ (h0 i)).ne')] at hlog
  simp_rw [log_rpow_self _ (h0 _)] at hlog
  rw [h2] at hlog
  rw [hvN]
  simp only [Real.negMulLog]
  have : ∑ i, -lam i * Real.log (lam i) = - ∑ i, lam i * Real.log (lam i) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
  rw [this]
  linarith

end Entropy

end

end ConstructiveMOE

open ConstructiveMOE in
theorem solution (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s)
    (hm : 1 ≤ m) (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L)
    (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε)
    (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : IsDensity ρ) :
    Real.log k - L ^ 2 / (k * (1 - ε) ^ 2) ≤ vonNeumann (Phi k m η L ρ) := by
  obtain ⟨hρpsd, hρtr⟩ := hρ
  have hL0 : 0 < L := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  set σ := Phi k m η L ρ with hσdef
  have hσpsd : σ.PosSemidef := Phi_psd k m η L ρ hρpsd
  have hσdiag : ∀ i, σ i i = (k : ℂ)⁻¹ := fun i => Phi_diag k m η L ρ hρtr i
  have hσtr : σ.trace = 1 := by
    rw [Matrix.trace]
    simp only [diag_apply, hσdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set D : Matrix (Fin k) (Fin k) ℂ := σ - (k : ℂ)⁻¹ • 1 with hDdef
  have hDH : D.IsHermitian := by
    refine hσpsd.1.sub ?_
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one]
    congr 1
    rw [show ((k : ℂ))⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.conj_ofReal _
  have hDd : ∀ i, D i i = 0 := by
    intro i; simp [hDdef, hσdiag]
  set x := ∑ i, ∑ j, ‖D i j‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hσsq : ∑ i, ∑ j, ‖σ i j‖ ^ 2 = x + 1 / k := by
    have e : ∀ i j, ‖σ i j‖ ^ 2 = ‖D i j‖ ^ 2 + (if i = j then ((k : ℝ)⁻¹) ^ 2 else 0) := by
      intro i j
      by_cases h : i = j
      · subst h
        rw [hDd, hσdiag, if_pos rfl]
        simp
      · rw [if_neg h, add_zero]
        simp [hDdef, h]
    simp_rw [e, Finset.sum_add_distrib]
    rw [hx]
    congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- trace identity
  have hkey := key_identity k m η L ρ hρpsd hρtr
  rw [← hσdef, ← hDdef] at hkey
  have hre : (ρ * (Fdamp k m η L * TA k m D * Fdamp k m η L)).trace.re = k * x := by
    rw [hkey, hx]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact Complex.ofReal_re _
  have hSA : IsSelfAdjoint (Fdamp k m η L * TA k m D * Fdamp k m η L) := by
    have hT : IsSelfAdjoint (TA k m D) := TA_hermitian k m D hDH
    have := IsSelfAdjoint.conjugate hT (Fdamp k m η L)
    have hF : star (Fdamp k m η L) = Fdamp k m η L := (F_herm k m η L).eq
    rw [hF] at this
    simpa [mul_assoc] using this
  have htr_le := trace_le_norm k m ρ _ hρpsd hρtr hSA
  have hFTF := FTF_HZ_le k m η L D hDH hDd
  have hs := Sset_le k m η L hL0 hm ε hε hnet
  have hs0 := Sset_nonneg k m η L
  have hhs : hsNorm D = Real.sqrt x := rfl
  have hbound : k * x ≤ Real.sqrt x * (L / (1 - ε)) := by
    calc k * x ≤ ‖Fdamp k m η L * TA k m D * Fdamp k m η L‖ := by rw [← hre]; exact htr_le
      _ ≤ hsNorm D * sSup (Sset k m η L) := hFTF
      _ ≤ Real.sqrt x * (L / (1 - ε)) := by
          rw [hhs]; exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
  have hxb : k * x ≤ L ^ 2 / (k * (1 - ε) ^ 2) := by
    by_cases hxz : x = 0
    · rw [hxz, mul_zero]; positivity
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have hxx : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0).symm
      have h2 : k * Real.sqrt x ≤ L / (1 - ε) := by
        have : Real.sqrt x * (k * Real.sqrt x) ≤ Real.sqrt x * (L / (1 - ε)) := by
          calc Real.sqrt x * (k * Real.sqrt x) = k * x := by
                rw [show Real.sqrt x * (k * Real.sqrt x) = k * (Real.sqrt x * Real.sqrt x) by ring,
                  Real.mul_self_sqrt hx0]
            _ ≤ _ := hbound
        exact le_of_mul_le_mul_left this hsq
      have h3 : Real.sqrt x ≤ L / (1 - ε) / k := by rw [le_div_iff₀ hk0]; linarith
      have h4 : x ≤ (L / (1 - ε) / k) ^ 2 := by
        calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
          _ ≤ (L / (1 - ε) / k) ^ 2 := pow_le_pow_left₀ hsq.le h3 2
      calc k * x ≤ k * (L / (1 - ε) / k) ^ 2 := mul_le_mul_of_nonneg_left h4 hk0.le
        _ = L ^ 2 / (k * (1 - ε) ^ 2) := by field_simp
  have hent := entropy_lb σ hσpsd hσtr
  rw [hσsq] at hent
  have hlog : Real.log (x + 1 / k) ≤ k * x - Real.log k := by
    have e : x + 1 / k = (1 + k * x) / k := by field_simp; ring
    rw [e, Real.log_div (by positivity) hk0.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + k * x by positivity)
    linarith
  linarith
