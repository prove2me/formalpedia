-- Prove2me | solution 1 for ConstructiveMOE.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:57:52.178234+00:00
-- url     : https://prove2.me/submissions/317a8022-0efa-4bf9-8e91-4997b8d486db

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping
import Theorems.hex_25.hex_f6.Thm_ConstructiveMOE_lemma_3_1

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open ConstructiveMOE

namespace L32

variable {n : Type} [Fintype n] [DecidableEq n]

lemma cont_fin (H : Matrix n n ℂ) (hH : IsSelfAdjoint H) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  have hH' : H.IsHermitian := hH
  rw [hH'.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn f

lemma inv_cfc (R : Matrix n n ℂ) (hR : 0 ≤ R) :
    (1 + R)⁻¹ = cfc (fun x : ℝ => (1 + x)⁻¹) R := by
  have hRsa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hR
  have hspec : ∀ x ∈ spectrum ℝ R, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hR hx
  apply Matrix.inv_eq_left_inv
  have h1 : (1 : Matrix n n ℂ) + R = cfc (fun x : ℝ => 1 + x) R := by
    rw [cfc_add R (fun _ => (1 : ℝ)) (fun x => x) (cont_fin R hRsa _) (cont_fin R hRsa _),
      cfc_const_one ℝ R hRsa, cfc_id' ℝ R hRsa]
  rw [h1, ← cfc_mul _ _ R (cont_fin R hRsa _) (cont_fin R hRsa _)]
  rw [← cfc_const_one ℝ R hRsa]
  apply cfc_congr
  intro x hx
  have : (1 + x) ≠ 0 := by linarith [hspec x hx]
  field_simp


lemma one_sub_F (R : Matrix n n ℂ) (hR : 0 ≤ R) : 0 ≤ 1 - (1 + R)⁻¹ := by
  have hRsa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hR
  have hspec : ∀ x ∈ spectrum ℝ R, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hR hx
  rw [inv_cfc R hR, ← cfc_const_one ℝ R hRsa,
    ← cfc_sub (fun _ => (1 : ℝ)) (fun x : ℝ => (1 + x)⁻¹) R (cont_fin R hRsa _) (cont_fin R hRsa _)]
  apply cfc_nonneg
  intro x hx
  have h0 := hspec x hx
  have : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

lemma FF_ge (R : Matrix n n ℂ) (hR : 0 ≤ R) :
    1 - (2 : ℝ) • R ≤ (1 + R)⁻¹ * (1 + R)⁻¹ := by
  have hRsa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hR
  have hspec : ∀ x ∈ spectrum ℝ R, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hR hx
  rw [inv_cfc R hR, ← cfc_mul _ _ R (cont_fin R hRsa _) (cont_fin R hRsa _)]
  have h1 : (1 : Matrix n n ℂ) - (2 : ℝ) • R = cfc (fun x : ℝ => 1 - 2 * x) R := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (fun x : ℝ => 2 * x) R (cont_fin R hRsa _) (cont_fin R hRsa _),
      cfc_const_one ℝ R hRsa, cfc_const_mul (2 : ℝ) (fun x => x) R (cont_fin R hRsa _),
      cfc_id' ℝ R hRsa]
  rw [h1]
  refine cfc_mono (fun x hx => ?_) (cont_fin R hRsa _) (cont_fin R hRsa _)
  have h0 := hspec x hx
  have hpos : 0 < 1 + x := by linarith
  rw [← mul_inv, ← sq, show ((1 + x) ^ 2)⁻¹ = 1 / (1 + x) ^ 2 from (one_div _).symm,
    le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x, mul_nonneg h0 (sq_nonneg x)]


lemma abs_le_pow (x : ℝ) (m : ℕ) (hm : 1 ≤ m) : |x| ≤ 1 + 2 * x ^ (2 * m) := by
  have hev : 0 ≤ x ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) m
  by_cases h : |x| ≤ 1
  · linarith
  · replace h := not_le.mp h
    have h1 : |x| ≤ |x| ^ (2 * m) := by
      calc |x| = |x| ^ 1 := (pow_one _).symm
        _ ≤ |x| ^ (2 * m) := pow_le_pow_right₀ h.le (by omega)
    have h2 : |x| ^ (2 * m) = x ^ (2 * m) := by
      rw [pow_abs]
      exact abs_of_nonneg hev
    linarith

lemma X_le (X : Matrix n n ℂ) (hX : IsSelfAdjoint X) (m : ℕ) (hm : 1 ≤ m) :
    X ≤ 1 + (2 : ℝ) • X ^ (2 * m) ∧ -X ≤ 1 + (2 : ℝ) • X ^ (2 * m) := by
  have e1 : (1 : Matrix n n ℂ) + (2 : ℝ) • X ^ (2 * m) =
      cfc (fun x : ℝ => 1 + 2 * x ^ (2 * m)) X := by
    rw [cfc_add X (fun _ => (1 : ℝ)) (fun x : ℝ => 2 * x ^ (2 * m)) (cont_fin X hX _)
      (cont_fin X hX _), cfc_const_one ℝ X hX,
      cfc_const_mul (2 : ℝ) (fun x : ℝ => x ^ (2 * m)) X (cont_fin X hX _),
      cfc_pow (fun x : ℝ => x) (2 * m) X (cont_fin X hX _) hX, cfc_id' ℝ X hX]
  have e2 : X = cfc (fun x : ℝ => x) X := (cfc_id' ℝ X hX).symm
  have e3 : -X = cfc (fun x : ℝ => -x) X := by
    rw [cfc_neg (fun x : ℝ => x) X, cfc_id' ℝ X hX]
  constructor
  · rw [e1]
    conv_lhs => rw [e2]
    refine cfc_mono (fun x _ => ?_) (cont_fin X hX _) (cont_fin X hX _)
    have := abs_le_pow x m hm
    linarith [le_abs_self x]
  · rw [e1, e3]
    refine cfc_mono (fun x _ => ?_) (cont_fin X hX _) (cont_fin X hX _)
    have := abs_le_pow x m hm
    linarith [neg_abs_le x]

lemma norm_le_one_of (Y : Matrix n n ℂ) (hY : IsSelfAdjoint Y) (h1 : Y ≤ 1) (h2 : -Y ≤ 1) :
    ‖Y‖ ≤ 1 := by
  have hs1 : ∀ x ∈ spectrum ℝ Y, x ≤ 1 := by
    have := (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) (a := Y) hY).mp
      (by rw [map_one]; exact h1)
    exact this
  have hs2 : ∀ x ∈ spectrum ℝ Y, -1 ≤ x := by
    have h3 : algebraMap ℝ (Matrix n n ℂ) (-1) ≤ Y := by
      rw [map_neg, map_one]
      have := neg_le_neg h2
      rwa [neg_neg] at this
    exact (algebraMap_le_iff_le_spectrum (r := (-1 : ℝ)) (a := Y) hY).mp h3
  have hYY : Y * Y ≤ algebraMap ℝ (Matrix n n ℂ) 1 := by
    have e : Y * Y = cfc (fun x : ℝ => x * x) Y := by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) Y (cont_fin Y hY _) (cont_fin Y hY _),
        cfc_id' ℝ Y hY]
    rw [e]
    refine cfc_le_algebraMap (fun x : ℝ => x * x) 1 Y (fun x hx => ?_) (cont_fin Y hY _) hY
    have a1 := hs1 x hx
    have a2 := hs2 x hx
    nlinarith
  have hnn : 0 ≤ Y * Y := by
    have := star_mul_self_nonneg Y
    rwa [hY.star_eq] at this
  have hn : ‖Y * Y‖ ≤ 1 := (CStarAlgebra.norm_le_iff_le_algebraMap (Y * Y) zero_le_one hnn).mpr hYY
  have hc : ‖Y * Y‖ = ‖Y‖ * ‖Y‖ := by
    have := CStarRing.norm_star_mul_self (x := Y)
    rwa [hY.star_eq] at this
  rw [hc] at hn
  nlinarith [norm_nonneg Y]


lemma FXF (R X : Matrix n n ℂ) (hR : 0 ≤ R) (hX : IsSelfAdjoint X) (m : ℕ) (hm : 1 ≤ m)
    (hXR : X ^ (2 * m) ≤ R) : ‖(1 + R)⁻¹ * X * (1 + R)⁻¹‖ ≤ 1 := by
  have hRsa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hR
  have hG : IsSelfAdjoint (1 + R)⁻¹ := by
    rw [inv_cfc R hR]
    exact cfc_predicate _ R
  have hPD : (1 + R).PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp hR)
  have hU : IsUnit (1 + R).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hGR : (1 + R)⁻¹ * (1 + R) = 1 := Matrix.nonsing_inv_mul _ hU
  have hRG : (1 + R) * (1 + R)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hU
  have hW : (1 : Matrix n n ℂ) + (2 : ℝ) • X ^ (2 * m) ≤ (1 + R) * (1 + R) := by
    have h1 : (1 : Matrix n n ℂ) + (2 : ℝ) • X ^ (2 * m) ≤ 1 + (2 : ℝ) • R := by
      rw [Matrix.le_iff]
      have h0 : (R - X ^ (2 * m)).PosSemidef := Matrix.le_iff.mp hXR
      have e : (1 + (2 : ℝ) • R) - (1 + (2 : ℝ) • X ^ (2 * m)) = (2 : ℝ) • (R - X ^ (2 * m)) := by
        rw [smul_sub]
        abel
      rw [e]
      exact h0.smul (by norm_num)
    have h2 : (1 : Matrix n n ℂ) + (2 : ℝ) • R ≤ (1 + R) * (1 + R) := by
      have e : (1 + R) * (1 + R) = (1 + (2 : ℝ) • R) + R * R := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, two_smul]
        abel
      rw [e]
      have : 0 ≤ R * R := by
        have := star_mul_self_nonneg R
        rwa [hRsa.star_eq] at this
      exact le_add_of_nonneg_right this
    exact h1.trans h2
  obtain ⟨hX1, hX2⟩ := X_le X hX m hm
  have hconj : ∀ Z : Matrix n n ℂ, Z ≤ (1 + R) * (1 + R) →
      (1 + R)⁻¹ * Z * (1 + R)⁻¹ ≤ 1 := by
    intro Z hZ
    have hGh : ((1 + R)⁻¹)ᴴ = (1 + R)⁻¹ := hG.star_eq
    have e : (1 + R)⁻¹ * ((1 + R) * (1 + R)) * (1 + R)⁻¹ = 1 := by
      rw [← mul_assoc, hGR, one_mul, hRG]
    have key : (1 + R)⁻¹ * Z * (1 + R)⁻¹ ≤ (1 + R)⁻¹ * ((1 + R) * (1 + R)) * (1 + R)⁻¹ := by
      rw [Matrix.le_iff]
      have h0 : ((1 + R) * (1 + R) - Z).PosSemidef := Matrix.le_iff.mp hZ
      have := h0.conjTranspose_mul_mul_same ((1 + R)⁻¹)
      rw [hGh] at this
      have e2 : (1 + R)⁻¹ * ((1 + R) * (1 + R)) * (1 + R)⁻¹ - (1 + R)⁻¹ * Z * (1 + R)⁻¹ =
          (1 + R)⁻¹ * ((1 + R) * (1 + R) - Z) * (1 + R)⁻¹ := by
        rw [mul_sub, sub_mul]
      rw [e2]
      exact this
    rwa [e] at key
  have h1 := hconj X (hX1.trans hW)
  have h2 := hconj (-X) (hX2.trans hW)
  have hY : IsSelfAdjoint ((1 + R)⁻¹ * X * (1 + R)⁻¹) := by
    unfold IsSelfAdjoint
    rw [star_mul, star_mul, hG.star_eq, hX.star_eq, mul_assoc]
  apply norm_le_one_of _ hY h1
  have e : -((1 + R)⁻¹ * X * (1 + R)⁻¹) = (1 + R)⁻¹ * (-X) * (1 + R)⁻¹ := by
    rw [mul_neg, neg_mul]
  rw [e]
  exact h2


end L32

namespace L32S

variable (k m η : ℕ) [NeZero k] (L : ℝ)

lemma TA_herm (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) : (TA k m A).IsHermitian := by
  unfold Matrix.IsHermitian TA
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg hij, if_neg (Ne.symm hij), Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have : star (A j i) = A i j := by
      have := congrFun (congrFun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [this]

lemma ER_herm {ι : Type} [DecidableEq ι] (a b : ι) : (ER a b).IsHermitian := by
  unfold Matrix.IsHermitian ER
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
    Matrix.conjTranspose_single]
  simp only [star_one, Complex.star_def, Complex.conj_ofReal, map_inv₀]
  rw [add_comm]

lemma EI_herm {ι : Type} [DecidableEq ι] (a b : ι) : (EI a b).IsHermitian := by
  unfold Matrix.IsHermitian EI
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
    Matrix.conjTranspose_single]
  simp only [star_one, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

lemma Aq_herm (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q).IsHermitian := by
  unfold Matrix.IsHermitian Aq
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp [Complex.star_def, Complex.conj_ofReal]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (ER_herm _ _).eq, (EI_herm _ _).eq]
    simp [Complex.star_def]


lemma pow_psd {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian)
    (m : ℕ) : (X ^ (2 * m)).PosSemidef := by
  have e : X ^ (2 * m) = (X ^ m)ᴴ * X ^ m := by
    rw [(hX.pow m).eq, ← pow_add, two_mul]
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma scaled_herm (q : Pairs (Fin k) → ℤ × ℤ) :
    ((L : ℂ)⁻¹ • TA k m (Aq q)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, (TA_herm k m _ (Aq_herm k q)).eq]
  simp [Complex.conj_ofReal]

lemma R_psd : (Rdamp k m η L).PosSemidef := by
  unfold Rdamp
  exact Matrix.posSemidef_sum _ (fun q _ => pow_psd _ (scaled_herm k m L q) m)

lemma term_le_R (q : Pairs (Fin k) → ℤ × ℤ) (hq : q ∈ qBox (Fin k) η) :
    ((L : ℂ)⁻¹ • TA k m (Aq q)) ^ (2 * m) ≤ Rdamp k m η L := by
  rw [Matrix.le_iff]
  unfold Rdamp
  rw [← Finset.add_sum_erase _ _ hq, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ (fun q _ => pow_psd _ (scaled_herm k m L q) m)


lemma map_conj_inv {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (M⁻¹).map (starRingEnd ℂ) = (M.map (starRingEnd ℂ))⁻¹ := by
  have h1 : ∀ N : Matrix ι ι ℂ, N.map (starRingEnd ℂ) = Nᴴᵀ := by
    intro N
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [h1, h1, Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]

lemma map_conj_smul {ι : Type} (c : ℂ) (M : Matrix ι ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

lemma map_conj_ct {ι : Type} (M : Matrix ι ι ℂ) :
    (Mᴴ).map (starRingEnd ℂ) = (M.map (starRingEnd ℂ))ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

lemma Ugen_real (i : Fin k) : (Ugen k m i).map (starRingEnd ℂ) = Ugen k m i := by
  ext x y
  simp only [Ugen, lamG, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma TA_map (A : Matrix (Fin k) (Fin k) ℂ) :
    (TA k m A).map (starRingEnd ℂ) = TA k m (A.map (starRingEnd ℂ)) := by
  unfold TA
  have e : ∀ N : Matrix (SLmod k m) (SLmod k m) ℂ, N.map (starRingEnd ℂ) =
      (starRingEnd ℂ).mapMatrix N := fun N => rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with hij
  · simp
  · have : ((Ugen k m i)ᴴ * Ugen k m j).map (starRingEnd ℂ) = (Ugen k m i)ᴴ * Ugen k m j := by
      rw [e, map_mul, ← e, ← e, map_conj_ct, Ugen_real, Ugen_real]
    rw [← e, map_conj_smul, this]
    simp

/-- The conjugate coordinate vector. -/
def qbar (q : Pairs (Fin k) → ℤ × ℤ) : Pairs (Fin k) → ℤ × ℤ := fun p => ((q p).1, -(q p).2)

lemma qbar_qbar (q : Pairs (Fin k) → ℤ × ℤ) : qbar k (qbar k q) = q := by
  funext p
  simp [qbar]

lemma qbar_mem (q : Pairs (Fin k) → ℤ × ℤ) (hq : q ∈ qBox (Fin k) η) : qbar k q ∈ qBox (Fin k) η := by
  unfold qBox at hq ⊢
  rw [Finset.mem_erase] at hq ⊢
  obtain ⟨hq0, hq1⟩ := hq
  refine ⟨fun h => hq0 ?_, ?_⟩
  · funext p
    have := congrFun h p
    simp only [qbar, Pi.zero_apply, Prod.mk_eq_zero, neg_eq_zero] at this
    exact Prod.ext this.1 this.2
  · rw [Fintype.mem_piFinset] at hq1 ⊢
    intro p
    have := hq1 p
    simp only [Finset.mem_product, Finset.mem_Icc] at this ⊢
    simp only [qbar]
    omega

lemma ER_real {ι : Type} [DecidableEq ι] (a b : ι) : (ER a b).map (starRingEnd ℂ) = ER a b := by
  ext i j
  simp only [ER, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> simp [Complex.conj_ofReal]

lemma EI_conj {ι : Type} [DecidableEq ι] (a b : ι) : (EI a b).map (starRingEnd ℂ) = -EI a b := by
  ext i j
  simp only [EI, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
    smul_eq_mul, Matrix.neg_apply]
  split_ifs <;> simp [Complex.conj_ofReal, div_eq_mul_inv]

lemma Aq_map (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q).map (starRingEnd ℂ) = Aq (qbar k q) := by
  unfold Aq
  have e : ∀ N : Matrix (Fin k) (Fin k) ℂ, N.map (starRingEnd ℂ) =
      (starRingEnd ℂ).mapMatrix N := fun N => rfl
  rw [map_conj_smul, e, map_sum]
  have hn : (∑ p, (((qbar k q p).1 : ℝ) ^ 2 + ((qbar k q p).2 : ℝ) ^ 2)) =
      ∑ p, (((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp [qbar]
  rw [hn]
  congr 1
  · simp [Complex.conj_ofReal]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [map_add, ← e, ← e, map_conj_smul, map_conj_smul, ER_real, EI_conj]
    simp [qbar]


lemma R_real : (Rdamp k m η L).map (starRingEnd ℂ) = Rdamp k m η L := by
  unfold Rdamp
  have e : ∀ N : Matrix (SLmod k m) (SLmod k m) ℂ, N.map (starRingEnd ℂ) =
      (starRingEnd ℂ).mapMatrix N := fun N => rfl
  rw [e, map_sum]
  have h1 : ∀ q : Pairs (Fin k) → ℤ × ℤ, (starRingEnd ℂ).mapMatrix (((L : ℂ)⁻¹ • TA k m (Aq q)) ^ (2 * m)) =
      ((L : ℂ)⁻¹ • TA k m (Aq (qbar k q))) ^ (2 * m) := by
    intro q
    rw [map_pow, ← e, map_conj_smul, TA_map, Aq_map]
    simp [Complex.conj_ofReal]
  simp only [h1]
  exact Finset.sum_nbij' (qbar k) (qbar k) (fun q hq => qbar_mem k η q hq)
    (fun q hq => qbar_mem k η q hq) (fun q _ => qbar_qbar k q) (fun q _ => qbar_qbar k q)
    (fun q _ => rfl)

lemma F_real : (Fdamp k m η L).map (starRingEnd ℂ) = Fdamp k m η L := by
  unfold Fdamp
  rw [map_conj_inv]
  congr 1
  have e : ∀ N : Matrix (SLmod k m) (SLmod k m) ℂ, N.map (starRingEnd ℂ) =
      (starRingEnd ℂ).mapMatrix N := fun N => rfl
  rw [e, map_add, map_one, ← e, R_real]


/-- The unnormalized net matrix. -/
noncomputable def Mq (q : Pairs (Fin k) → ℤ × ℤ) : Matrix (Fin k) (Fin k) ℂ :=
  ∑ p : Pairs (Fin k), (((q p).1 : ℂ) • ER p.1.1 p.1.2 + ((q p).2 : ℂ) • EI p.1.1 p.1.2)

lemma ER_apply_pair (p p' : Pairs (Fin k)) :
    ER p'.1.1 p'.1.2 p.1.1 p.1.2 = if p' = p then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  have hp := p.2
  have hp' := p'.2
  simp only [ER, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : p' = p
  · subst h
    simp only [and_self, if_true, if_true]
    have : ¬ (p'.1.2 = p'.1.1 ∧ p'.1.1 = p'.1.2) := fun h' => by omega
    rw [if_neg this]
    ring
  · rw [if_neg h]
    have h1 : ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) := fun h' => h (Subtype.ext (Prod.ext h'.1 h'.2))
    have h2 : ¬ (p'.1.2 = p.1.1 ∧ p'.1.1 = p.1.2) := fun h' => by omega
    rw [if_neg h1, if_neg h2]
    ring

lemma ER_apply_pair' (p p' : Pairs (Fin k)) :
    ER p'.1.1 p'.1.2 p.1.2 p.1.1 = if p' = p then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  have hp := p.2
  have hp' := p'.2
  simp only [ER, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : p' = p
  · subst h
    have : ¬ (p'.1.1 = p'.1.2 ∧ p'.1.2 = p'.1.1) := fun h' => by omega
    rw [if_neg this, if_pos ⟨rfl, rfl⟩, if_pos rfl]
    ring
  · rw [if_neg h]
    have h1 : ¬ (p'.1.2 = p.1.2 ∧ p'.1.1 = p.1.1) := fun h' => h (Subtype.ext (Prod.ext h'.2 h'.1))
    have h2 : ¬ (p'.1.1 = p.1.2 ∧ p'.1.2 = p.1.1) := fun h' => by omega
    rw [if_neg h1, if_neg h2]
    ring

lemma EI_apply_pair (p p' : Pairs (Fin k)) :
    EI p'.1.1 p'.1.2 p.1.1 p.1.2 = if p' = p then Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have hp := p.2
  have hp' := p'.2
  simp only [EI, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : p' = p
  · subst h
    have : ¬ (p'.1.2 = p'.1.1 ∧ p'.1.1 = p'.1.2) := fun h' => by omega
    rw [if_neg this, if_pos ⟨rfl, rfl⟩, if_pos rfl]
    ring
  · rw [if_neg h]
    have h1 : ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) := fun h' => h (Subtype.ext (Prod.ext h'.1 h'.2))
    have h2 : ¬ (p'.1.2 = p.1.1 ∧ p'.1.1 = p.1.2) := fun h' => by omega
    rw [if_neg h1, if_neg h2]
    ring

lemma EI_apply_pair' (p p' : Pairs (Fin k)) :
    EI p'.1.1 p'.1.2 p.1.2 p.1.1 = if p' = p then -(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) else 0 := by
  have hp := p.2
  have hp' := p'.2
  simp only [EI, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : p' = p
  · subst h
    have : ¬ (p'.1.1 = p'.1.2 ∧ p'.1.2 = p'.1.1) := fun h' => by omega
    rw [if_neg this, if_pos ⟨rfl, rfl⟩, if_pos rfl]
    ring
  · rw [if_neg h]
    have h1 : ¬ (p'.1.2 = p.1.2 ∧ p'.1.1 = p.1.1) := fun h' => h (Subtype.ext (Prod.ext h'.2 h'.1))
    have h2 : ¬ (p'.1.1 = p.1.2 ∧ p'.1.2 = p.1.1) := fun h' => by omega
    rw [if_neg h1, if_neg h2]
    ring

lemma Mq_pair (q : Pairs (Fin k) → ℤ × ℤ) (p : Pairs (Fin k)) :
    Mq k q p.1.1 p.1.2 = (((q p).1 : ℂ) + ((q p).2 : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  unfold Mq
  rw [Matrix.sum_apply, Finset.sum_eq_single p]
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      ER_apply_pair, EI_apply_pair, if_pos rfl, if_pos rfl]
    ring
  · intro b _ hb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ER_apply_pair, EI_apply_pair,
      if_neg hb, mul_zero, add_zero]
  · simp

lemma Mq_pair' (q : Pairs (Fin k) → ℤ × ℤ) (p : Pairs (Fin k)) :
    Mq k q p.1.2 p.1.1 = (((q p).1 : ℂ) - ((q p).2 : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  unfold Mq
  rw [Matrix.sum_apply, Finset.sum_eq_single p]
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      ER_apply_pair', EI_apply_pair', if_pos rfl, if_pos rfl]
    ring
  · intro b _ hb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ER_apply_pair', EI_apply_pair',
      if_neg hb, mul_zero, add_zero]
  · simp

lemma Mq_diag (q : Pairs (Fin k) → ℤ × ℤ) (i : Fin k) : Mq k q i i = 0 := by
  unfold Mq
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hp := p.2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ER, EI, Matrix.sub_apply,
    Matrix.single_apply]
  have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => by omega
  have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => by omega
  rw [if_neg h1, if_neg h2]
  ring


lemma normsq_pair (x y : ℤ) :
    ‖(((x : ℂ) + (y : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ))‖ ^ 2 = ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / 2 := by
  rw [norm_div, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  congr 1
  rw [← Complex.normSq_eq_norm_sq]
  have : ((x : ℂ) + (y : ℂ) * Complex.I) = (((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.normSq_add_mul_I]

lemma normsq_pair' (x y : ℤ) :
    ‖(((x : ℂ) - (y : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ))‖ ^ 2 = ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / 2 := by
  have : ((x : ℂ) - (y : ℂ) * Complex.I) = ((x : ℂ) + ((-y : ℤ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [this, normsq_pair]
  push_cast
  ring_nf

lemma sum_sq_Mq (q : Pairs (Fin k) → ℤ × ℤ) :
    ∑ i, ∑ j, ‖Mq k q i j‖ ^ 2 = ∑ p, (((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2) := by
  set g : Fin k × Fin k → ℝ := fun x => ‖Mq k q x.1 x.2‖ ^ 2 with hg
  have e0 : ∑ i, ∑ j, ‖Mq k q i j‖ ^ 2 = ∑ x : Fin k × Fin k, g x := by
    rw [Fintype.sum_prod_type]
  rw [e0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k × Fin k => x.1 < x.2)]
  have hsub : ∀ f : Fin k × Fin k → ℝ,
      ∑ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2), f x =
        ∑ p : Pairs (Fin k), f p.1 := fun f => Finset.sum_subtype _ (fun x => by simp) f
  have e1 := hsub g
  have e2 : ∑ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => ¬ x.1 < x.2), g x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.2 < x.1), g x := by
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact not_lt.mpr hx.le
    · intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hx'
      have : x.1 = x.2 := le_antisymm hx' hx
      simp only [hg, this, Mq_diag, norm_zero]
      ring
  have e3 : ∑ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.2 < x.1), g x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2), g x.swap := by
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      rfl
    · intro x _
      rfl
    · intro x _
      rfl
  have e4 := hsub (fun x => g x.swap)
  rw [e1, e2, e3, e4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [hg, Prod.fst_swap, Prod.snd_swap]
  rw [Mq_pair, Mq_pair', normsq_pair, normsq_pair']
  ring

lemma hsNorm_Aq (q : Pairs (Fin k) → ℤ × ℤ) (hq : q ∈ qBox (Fin k) η) : hsNorm (Aq q) = 1 := by
  set S := ∑ p, (((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2) with hS
  have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
  have hSpos : 0 < S := by
    obtain ⟨p, hp⟩ : ∃ p, q p ≠ 0 := by
      by_contra h
      push_neg at h
      exact hq0 (funext h)
    have hle : ((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun p => ((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2)
        (fun p _ => by positivity) (Finset.mem_univ p)
    have : 0 < ((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2 := by
      by_cases h1 : (q p).1 = 0
      · have h2 : (q p).2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
        have : (0 : ℝ) < ((q p).2 : ℝ) ^ 2 := by
          have : ((q p).2 : ℝ) ≠ 0 := by exact_mod_cast h2
          positivity
        nlinarith [sq_nonneg ((q p).1 : ℝ)]
      · have : (0 : ℝ) < ((q p).1 : ℝ) ^ 2 := by
          have : ((q p).1 : ℝ) ≠ 0 := by exact_mod_cast h1
          positivity
        nlinarith [sq_nonneg ((q p).2 : ℝ)]
    linarith
  have hA : Aq q = ((Real.sqrt S : ℝ) : ℂ)⁻¹ • Mq k q := rfl
  unfold hsNorm
  rw [hA]
  have h1 : ∀ i j, ‖(((Real.sqrt S : ℝ) : ℂ)⁻¹ • Mq k q) i j‖ ^ 2 = S⁻¹ * ‖Mq k q i j‖ ^ 2 := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hSpos.le]
  simp only [h1, ← Finset.mul_sum]
  rw [sum_sq_Mq, ← hS, inv_mul_cancel₀ hSpos.ne', Real.sqrt_one]


lemma card_pairs : 2 * Fintype.card (Pairs (Fin k)) = k * (k - 1) := by
  have h1 : Fintype.card (Pairs (Fin k)) =
      (Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2)).card := by
    rw [Fintype.card_subtype]
  have h2 : (Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2)).card =
      (Finset.univ.filter (fun x : Fin k × Fin k => x.2 < x.1)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      rfl
    · intro x _
      rfl
  have h3 : (Finset.univ.filter (fun x : Fin k × Fin k => x.1 = x.2)).card = k := by
    have : Finset.univ.filter (fun x : Fin k × Fin k => x.1 = x.2) =
        Finset.univ.map ⟨fun i : Fin k => (i, i), fun a b h => congrArg Prod.fst h⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h
        exact ⟨x.1, Prod.ext rfl h⟩
      · rintro ⟨i, rfl⟩
        rfl
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h4 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k × Fin k))) (fun x : Fin k × Fin k => x.1 < x.2)
  have h5 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun x : Fin k × Fin k => ¬ x.1 < x.2)) (fun x : Fin k × Fin k => x.2 < x.1)
  have h6 : (Finset.univ.filter (fun x : Fin k × Fin k => ¬ x.1 < x.2)).filter
      (fun x : Fin k × Fin k => x.2 < x.1) = Finset.univ.filter (fun x : Fin k × Fin k => x.2 < x.1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨not_lt.mpr h.le, h⟩
  have h7 : (Finset.univ.filter (fun x : Fin k × Fin k => ¬ x.1 < x.2)).filter
      (fun x : Fin k × Fin k => ¬ x.2 < x.1) = Finset.univ.filter (fun x : Fin k × Fin k => x.1 = x.2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · intro h
      exact le_antisymm h.2 h.1
    · intro h
      exact ⟨h.symm.le, h.le⟩
  rw [h6, h7, h3] at h5
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h4
  rw [h1]
  have : k * (k - 1) = k * k - k := by
    rw [Nat.mul_sub_one]
  rw [this]
  omega

lemma card_qBox : ((qBox (Fin k) η).card : ℝ) ≤ (2 * (η : ℝ) + 1) ^ (k * (k - 1)) := by
  unfold qBox
  have h1 : ((Fintype.piFinset fun _ : Pairs (Fin k) =>
      Finset.Icc (-(η : ℤ)) η ×ˢ Finset.Icc (-(η : ℤ)) η).erase 0).card ≤
      (Fintype.piFinset fun _ : Pairs (Fin k) =>
        Finset.Icc (-(η : ℤ)) η ×ˢ Finset.Icc (-(η : ℤ)) η).card := Finset.card_erase_le
  have h2 : (Fintype.piFinset fun _ : Pairs (Fin k) =>
      Finset.Icc (-(η : ℤ)) η ×ˢ Finset.Icc (-(η : ℤ)) η).card = (2 * η + 1) ^ (k * (k - 1)) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_product,
      Int.card_Icc, ← card_pairs k]
    have : (↑η + 1 - -↑η : ℤ).toNat = 2 * η + 1 := by omega
    rw [this, pow_mul, sq]
  have h3 : ((qBox (Fin k) η).card : ℝ) ≤ ((2 * η + 1) ^ (k * (k - 1)) : ℕ) := by
    unfold qBox
    exact_mod_cast h1.trans h2.le
  calc ((qBox (Fin k) η).card : ℝ) ≤ ((2 * η + 1) ^ (k * (k - 1)) : ℕ) := h3
    _ = (2 * (η : ℝ) + 1) ^ (k * (k - 1)) := by push_cast; ring


lemma ntr_re (X : Matrix (SLmod k m) (SLmod k m) ℂ) :
    (ntr X).re = (X.trace).re / (Fintype.card (SLmod k m) : ℝ) := by
  unfold ntr
  rw [Complex.div_natCast_re]

lemma tr_re_nonneg (X : Matrix (SLmod k m) (SLmod k m) ℂ) (hX : X.PosSemidef) : 0 ≤ (X.trace).re :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

end L32S

open L32 L32S in
theorem solution (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s) (hm : 1 ≤ m)
    (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L) :
    ((∀ g h, (Fdamp k m η L g h).im = 0) ∧ (Fdamp k m η L)ᵀ = Fdamp k m η L) ∧
    ((Fdamp k m η L).PosDef ∧ (1 - Fdamp k m η L).PosSemidef) ∧
    (1 - 2 * (ntr (Rdamp k m η L)).re ≤ (ntr (Fdamp k m η L * Fdamp k m η L)).re ∧
      1 - 2 * (2 * (η : ℝ) + 1) ^ (k * (k - 1)) * (3 / L) ^ (2 * m) ≤
        (ntr (Fdamp k m η L * Fdamp k m η L)).re) ∧
    ∀ q ∈ qBox (Fin k) η, opNorm (Fdamp k m η L * TA k m (Aq q) * Fdamp k m η L) ≤ L := by
  have hRpsd := R_psd k m η L
  have hR0 : 0 ≤ Rdamp k m η L := Matrix.nonneg_iff_posSemidef.mpr hRpsd
  have hFdef : Fdamp k m η L = (1 + Rdamp k m η L)⁻¹ := rfl
  have hFPD : (Fdamp k m η L).PosDef := by
    rw [hFdef]
    exact (Matrix.PosDef.one.add_posSemidef hRpsd).inv
  have hL0 : 0 < L := by linarith
  have hN : (0 : ℝ) < (Fintype.card (SLmod k m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- (c1)
  have hc1 : 1 - 2 * (ntr (Rdamp k m η L)).re ≤ (ntr (Fdamp k m η L * Fdamp k m η L)).re := by
    have h1 := FF_ge (Rdamp k m η L) hR0
    rw [← hFdef] at h1
    have h2 := tr_re_nonneg k m _ (Matrix.le_iff.mp h1)
    rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Complex.sub_re] at h2
    rw [ntr_re, ntr_re, le_div_iff₀ hN, sub_mul, mul_assoc, div_mul_cancel₀ _ hN.ne', one_mul]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.natCast_re] at h2
    linarith
  refine ⟨⟨fun g h => ?_, ?_⟩, ⟨hFPD, ?_⟩, ⟨hc1, ?_⟩, ?_⟩
  · have := congrFun (congrFun (F_real k m η L) g) h
    rw [Matrix.map_apply] at this
    exact Complex.conj_eq_iff_im.mp this
  · ext g h
    rw [Matrix.transpose_apply]
    have h1 : (Fdamp k m η L)ᴴ g h = Fdamp k m η L g h := by rw [hFPD.1.eq]
    rw [Matrix.conjTranspose_apply] at h1
    have h2 := congrFun (congrFun (F_real k m η L) h) g
    rw [Matrix.map_apply] at h2
    rw [← h1]
    exact h2.symm
  · rw [hFdef]
    exact Matrix.nonneg_iff_posSemidef.mp (one_sub_F _ hR0)
  · -- (c2)
    have hR : (ntr (Rdamp k m η L)).re ≤ (2 * (η : ℝ) + 1) ^ (k * (k - 1)) * (3 / L) ^ (2 * m) := by
      have e1 : (ntr (Rdamp k m η L)).re =
          ∑ q ∈ qBox (Fin k) η, (L⁻¹) ^ (2 * m) * (ntr (TA k m (Aq q) ^ (2 * m))).re := by
        unfold Rdamp
        rw [ntr_re, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [smul_pow, Matrix.trace_smul, ntr_re, smul_eq_mul, Complex.mul_re]
        have : ((L : ℂ)⁻¹ ^ (2 * m)) = ((L⁻¹ ^ (2 * m) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]
      have e2 : ∀ q ∈ qBox (Fin k) η, (ntr (TA k m (Aq q) ^ (2 * m))).re ≤ 3 ^ (2 * m) := by
        intro q hq
        obtain ⟨h1, h2, h3⟩ := ConstructiveMOE.lemma_3_1 k m hk hm (Aq q) (Aq_herm k q)
          (hsNorm_Aq k η q hq)
        rw [h1]
        have := (Complex.le_def.mp h2).1
        rw [Complex.ofReal_re] at this
        linarith
      rw [e1]
      calc ∑ q ∈ qBox (Fin k) η, (L⁻¹) ^ (2 * m) * (ntr (TA k m (Aq q) ^ (2 * m))).re
          ≤ ∑ q ∈ qBox (Fin k) η, (L⁻¹) ^ (2 * m) * 3 ^ (2 * m) :=
            Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (e2 q hq) (by positivity))
        _ = ((qBox (Fin k) η).card : ℝ) * (3 / L) ^ (2 * m) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_pow, div_eq_mul_inv, inv_pow, mul_comm (3 ^ _)]
        _ ≤ (2 * (η : ℝ) + 1) ^ (k * (k - 1)) * (3 / L) ^ (2 * m) :=
            mul_le_mul_of_nonneg_right (card_qBox k η) (by positivity)
    linarith
  · -- (d)
    intro q hq
    set X := (L : ℂ)⁻¹ • TA k m (Aq q) with hX
    have hXsa : IsSelfAdjoint X := scaled_herm k m L q
    have hXR := term_le_R k m η L q hq
    have hT : TA k m (Aq q) = (L : ℂ) • X := by
      rw [hX, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL0.ne'), one_smul]
    have hY := FXF (Rdamp k m η L) X hR0 hXsa m hm hXR
    rw [← hFdef] at hY
    unfold opNorm
    rw [← Matrix.cstar_norm_def, hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hL0]
    calc L * ‖Fdamp k m η L * X * Fdamp k m η L‖ ≤ L * 1 := mul_le_mul_of_nonneg_left hY hL0.le
      _ = L := mul_one L
