-- Prove2me | solution 1 for FiniteEnergyPlane.enorm_add_enorm_le_eLpNorm_cylJet
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:42:05.609163+00:00
-- url     : https://prove2.me/submissions/0a32c880-60b7-48af-bf3f-fa3c6700600b

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_f2.hex_11.Thm_FiniteEnergyPlane_enorm_pow_four_le_lintegral_ball
import Theorems.hex_7a.hex_c7.Thm_FiniteEnergyPlane_exists_ball_cylWeight_comparable



namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ENNReal

namespace KRRM

lemma continuous_cylWeight (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) :=
  continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm

lemma cylWeight_eq_zero {Γ₀ : Finset ℂ} {p : ℂ} (hp : p ∈ Γ₀) : cylWeight Γ₀ p = 0 :=
  Finset.prod_eq_zero hp (by simp)

lemma measurable_dens (Γ₀ : Finset ℂ) :
    Measurable fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) :=
  (((continuous_cylWeight Γ₀).measurable.inv).pow_const 2).ennreal_ofReal

lemma eLp4 {F : Type*} [NormedAddCommGroup F] (f : ℂ → F) (μ : Measure ℂ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ y, ‖f y‖ₑ ^ 4 ∂μ := by
  have h4 : (4 : ℝ≥0∞) = ((4 : NNReal) : ℝ≥0∞) := by norm_num
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 4) (by norm_num)
  have e1 : ((4 : NNReal) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [e1, ENNReal.rpow_natCast] at this
  rw [h4, this]
  congr 1
  funext y
  rw [ENNReal.rpow_natCast]

lemma pos_of_le {r κ w : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hw0 : 0 ≤ w) (h : r ≤ κ * w) : 0 < w := by
  rcases hw0.lt_or_eq with h' | h'
  · exact h'
  · rw [← h', mul_zero] at h; linarith

/-- Integrals over an adapted disc are bounded by the weighted integral. -/
lemma setLIntegral_le {Γ₀ : Finset ℂ} {c : ℂ} {r κ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hB : ball c r ⊆ ball (0 : ℂ) 1)
    (hw : ∀ y ∈ ball c r, r ≤ κ * cylWeight Γ₀ y ∧ cylWeight Γ₀ y ≤ κ * r)
    {F : Type*} [NormedAddCommGroup F] (f : ℂ → F) :
    ∫⁻ y in ball c r, ‖f y‖ₑ ^ 4 ≤
      ENNReal.ofReal ((κ * r) ^ 2) * ∫⁻ y, ‖f y‖ₑ ^ 4 ∂cylDiskMeasure Γ₀ := by
  have hden : ∀ y ∈ ball c r,
      1 ≤ ENNReal.ofReal ((κ * r) ^ 2) * ENNReal.ofReal ((cylWeight Γ₀ y)⁻¹ ^ 2) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hw y hy
    have hwpos : 0 < cylWeight Γ₀ y :=
      pos_of_le hr hκ (Finset.prod_nonneg fun _ _ => norm_nonneg _) h1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hwpos.le h2 2
  have hμ : (cylDiskMeasure Γ₀).restrict (ball c r) =
      (volume.restrict (ball c r)).withDensity
        (fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) := by
    unfold cylDiskMeasure
    rw [restrict_withDensity measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 hB]
  calc ∫⁻ y in ball c r, ‖f y‖ₑ ^ 4
      ≤ ∫⁻ y in ball c r, ENNReal.ofReal ((κ * r) ^ 2) *
          (ENNReal.ofReal ((cylWeight Γ₀ y)⁻¹ ^ 2) * ‖f y‖ₑ ^ 4) := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        rw [← mul_assoc]
        calc ‖f y‖ₑ ^ 4 = 1 * ‖f y‖ₑ ^ 4 := (one_mul _).symm
          _ ≤ _ := by gcongr; exact hden y hy
    _ = ENNReal.ofReal ((κ * r) ^ 2) * ∫⁻ y in ball c r,
          ENNReal.ofReal ((cylWeight Γ₀ y)⁻¹ ^ 2) * ‖f y‖ₑ ^ 4 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((κ * r) ^ 2) * ∫⁻ y in ball c r, ‖f y‖ₑ ^ 4 ∂cylDiskMeasure Γ₀ := by
        rw [hμ, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_dens Γ₀)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) (by positivity)

lemma setLIntegral_pow_le {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {s : Set ℂ} (hs : MeasurableSet s) {f : ℂ → F} {g : ℂ → G} {a : ℝ≥0∞}
    (h : ∀ y ∈ s, ‖f y‖ₑ ≤ a * ‖g y‖ₑ) (ha : a ≠ ⊤) :
    ∫⁻ y in s, ‖f y‖ₑ ^ 4 ≤ a ^ 4 * ∫⁻ y in s, ‖g y‖ₑ ^ 4 := by
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ha)]
  refine setLIntegral_mono' hs fun y hy => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ bot_le (h y hy) 4

lemma one_le_of {r κ w : ℝ} (hr : 0 < r) (h : r ≤ κ * w) : 1 ≤ κ / r * w := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith

lemma norm_fderiv_le {Γ₀ : Finset ℂ} {r κ : ℝ} {y : ℂ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (h1 : r ≤ κ * cylWeight Γ₀ y) (v : ℂ → ℂ) :
    ‖fderiv ℝ v y‖ₑ ≤ ENNReal.ofReal (κ / r) * ‖cylWeight Γ₀ y • iteratedFDeriv ℝ 1 v y‖ₑ := by
  have hw : 0 < cylWeight Γ₀ y :=
    pos_of_le (w := cylWeight Γ₀ y) hr hκ (Finset.prod_nonneg fun _ _ => norm_nonneg _) h1
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul, norm_iteratedFDeriv_one, Real.norm_eq_abs, abs_of_pos hw]
  have h := one_le_of hr h1
  calc ‖fderiv ℝ v y‖ = 1 * ‖fderiv ℝ v y‖ := (one_mul _).symm
    _ ≤ (κ / r * cylWeight Γ₀ y) * ‖fderiv ℝ v y‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

lemma norm_fderiv2_le {Γ₀ : Finset ℂ} {r κ : ℝ} {y : ℂ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (h1 : r ≤ κ * cylWeight Γ₀ y) (v : ℂ → ℂ) :
    ‖fderiv ℝ (fderiv ℝ v) y‖ₑ ≤
      ENNReal.ofReal ((κ / r) ^ 2) * ‖cylWeight Γ₀ y ^ 2 • iteratedFDeriv ℝ 2 v y‖ₑ := by
  have hw : 0 < cylWeight Γ₀ y :=
    pos_of_le (w := cylWeight Γ₀ y) hr hκ (Finset.prod_nonneg fun _ _ => norm_nonneg _) h1
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e : ‖fderiv ℝ (fderiv ℝ v) y‖ = ‖iteratedFDeriv ℝ 2 v y‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h : 1 ≤ (κ / r) ^ 2 * cylWeight Γ₀ y ^ 2 := by
    rw [← mul_pow]; exact one_le_pow₀ (one_le_of hr h1)
  calc ‖iteratedFDeriv ℝ 2 v y‖ = 1 * ‖iteratedFDeriv ℝ 2 v y‖ := (one_mul _).symm
    _ ≤ ((κ / r) ^ 2 * cylWeight Γ₀ y ^ 2) * ‖iteratedFDeriv ℝ 2 v y‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

lemma norm_wD_le {Γ₀ : Finset ℂ} {r κ : ℝ} {z : ℂ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (h2 : cylWeight Γ₀ z ≤ κ * r) (v : ℂ → ℂ) :
    ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ₑ ≤ ENNReal.ofReal (κ * r) * ‖fderiv ℝ v z‖ₑ := by
  have hw0 : 0 ≤ cylWeight Γ₀ z := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul, norm_iteratedFDeriv_one, Real.norm_eq_abs, abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

lemma ofReal_mul_le {a b K : ℝ} (ha : 0 ≤ a) (h : a * b ≤ K) :
    ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal K := by
  rw [← ENNReal.ofReal_mul ha]; exact ENNReal.ofReal_le_ofReal h

lemma le_of_pow_four {a S : ℝ≥0∞} {K : ℝ} (hK : 1 ≤ K) (h : a ^ 4 ≤ ENNReal.ofReal K * S ^ 4) :
    a ≤ ENNReal.ofReal K * S := by
  rw [← ENNReal.pow_le_pow_left_iff (n := 4) (by norm_num)]
  refine h.trans ?_
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hK)
    (by norm_num)

lemma sum_pow_four_le (E0 E1 E2 : ℝ≥0∞) :
    E0 ^ 4 + E1 ^ 4 + E2 ^ 4 ≤ 3 * (E0 + E1 + E2) ^ 4 := by
  have h0 : E0 ^ 4 ≤ (E0 + E1 + E2) ^ 4 :=
    pow_le_pow_left₀ bot_le (le_add_right (le_add_right le_rfl)) 4
  have h1 : E1 ^ 4 ≤ (E0 + E1 + E2) ^ 4 :=
    pow_le_pow_left₀ bot_le (le_add_right (le_add_left le_rfl)) 4
  have h2 : E2 ^ 4 ≤ (E0 + E1 + E2) ^ 4 := pow_le_pow_left₀ bot_le (le_add_left le_rfl) 4
  calc E0 ^ 4 + E1 ^ 4 + E2 ^ 4 ≤ (E0 + E1 + E2) ^ 4 + (E0 + E1 + E2) ^ 4 + (E0 + E1 + E2) ^ 4 :=
        add_le_add (add_le_add h0 h1) h2
    _ = 3 * (E0 + E1 + E2) ^ 4 := by ring

end KRRM

namespace KRRM

lemma alg1 {κ C₀ K0 r : ℝ} {a I0 I1 J0 J1 J2 : ℝ≥0∞} (hκ0 : 0 ≤ κ) (hr : 0 < r)
    (hK : ∀ m : ℕ, m ≤ 14 → ENNReal.ofReal C₀ * ENNReal.ofReal (κ ^ m) ≤ ENNReal.ofReal K0)
    (h : ENNReal.ofReal (r ^ 2) * a ≤ ENNReal.ofReal C₀ * (I0 + ENNReal.ofReal (r ^ 4) * I1))
    (A0 : I0 ≤ ENNReal.ofReal ((κ * r) ^ 2) * J0)
    (P1 : I1 ≤ ENNReal.ofReal (κ / r) ^ 4 * (ENNReal.ofReal ((κ * r) ^ 2) * J1)) :
    a ≤ ENNReal.ofReal K0 * (J0 + J1 + J2) := by
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hrr : r ≠ 0 := hr.ne'
  have e1 : ENNReal.ofReal ((κ * r) ^ 2) = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (κ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
  have e2 : ENNReal.ofReal (r ^ 4) * (ENNReal.ofReal (κ / r) ^ 4 *
      ENNReal.ofReal ((κ * r) ^ 2)) = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (κ ^ 6) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  refine (ENNReal.mul_le_mul_iff_right hr2 ENNReal.ofReal_ne_top).1 (h.trans ?_)
  calc ENNReal.ofReal C₀ * (I0 + ENNReal.ofReal (r ^ 4) * I1)
      ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal ((κ * r) ^ 2) * J0 + ENNReal.ofReal (r ^ 4) *
          (ENNReal.ofReal (κ / r) ^ 4 * (ENNReal.ofReal ((κ * r) ^ 2) * J1))) := by
        gcongr
    _ = ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal C₀ * ENNReal.ofReal (κ ^ 2) * J0 +
          ENNReal.ofReal C₀ * ENNReal.ofReal (κ ^ 6) * J1) := by
        rw [show ENNReal.ofReal (r ^ 4) * (ENNReal.ofReal (κ / r) ^ 4 *
            (ENNReal.ofReal ((κ * r) ^ 2) * J1)) = (ENNReal.ofReal (r ^ 4) *
            (ENNReal.ofReal (κ / r) ^ 4 * ENNReal.ofReal ((κ * r) ^ 2))) * J1 by ring, e2, e1]
        ring
    _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal K0 * J0 + ENNReal.ofReal K0 * J1) := by
        gcongr
        · exact hK 2 (by norm_num)
        · exact hK 6 (by norm_num)
    _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal K0 * (J0 + J1 + J2)) := by
        gcongr
        rw [mul_add, mul_add]
        exact le_add_right le_rfl

lemma alg2 {κ C₁ K0 r : ℝ} {a b I1 I2 J0 J1 J2 : ℝ≥0∞} (hκ0 : 0 ≤ κ) (hr : 0 < r)
    (hK : ∀ m : ℕ, m ≤ 14 → ENNReal.ofReal C₁ * ENNReal.ofReal (κ ^ m) ≤ ENNReal.ofReal K0)
    (h : ENNReal.ofReal (r ^ 2) * b ≤ ENNReal.ofReal C₁ * (I1 + ENNReal.ofReal (r ^ 4) * I2))
    (p3 : a ≤ ENNReal.ofReal (κ * r) ^ 4 * b)
    (P1 : I1 ≤ ENNReal.ofReal (κ / r) ^ 4 * (ENNReal.ofReal ((κ * r) ^ 2) * J1))
    (P2 : I2 ≤ ENNReal.ofReal ((κ / r) ^ 2) ^ 4 * (ENNReal.ofReal ((κ * r) ^ 2) * J2)) :
    a ≤ ENNReal.ofReal K0 * (J0 + J1 + J2) := by
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hrr : r ≠ 0 := hr.ne'
  have e3 : ENNReal.ofReal (κ * r) ^ 4 * (ENNReal.ofReal (κ / r) ^ 4 *
      ENNReal.ofReal ((κ * r) ^ 2)) = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (κ ^ 10) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have e4 : ENNReal.ofReal (κ * r) ^ 4 * (ENNReal.ofReal (r ^ 4) *
      (ENNReal.ofReal ((κ / r) ^ 2) ^ 4 * ENNReal.ofReal ((κ * r) ^ 2))) =
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (κ ^ 14) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  refine (ENNReal.mul_le_mul_iff_right hr2 ENNReal.ofReal_ne_top).1 ?_
  calc ENNReal.ofReal (r ^ 2) * a
      ≤ ENNReal.ofReal (κ * r) ^ 4 * (ENNReal.ofReal (r ^ 2) * b) := by
        calc ENNReal.ofReal (r ^ 2) * a
            ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (κ * r) ^ 4 * b) := by gcongr
          _ = _ := by ring
    _ ≤ ENNReal.ofReal (κ * r) ^ 4 * (ENNReal.ofReal C₁ *
          (ENNReal.ofReal (κ / r) ^ 4 * (ENNReal.ofReal ((κ * r) ^ 2) * J1) +
            ENNReal.ofReal (r ^ 4) * (ENNReal.ofReal ((κ / r) ^ 2) ^ 4 *
              (ENNReal.ofReal ((κ * r) ^ 2) * J2)))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        gcongr
    _ = ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal C₁ * ENNReal.ofReal (κ ^ 10) * J1 +
          ENNReal.ofReal C₁ * ENNReal.ofReal (κ ^ 14) * J2) := by
        rw [show ENNReal.ofReal (κ * r) ^ 4 * (ENNReal.ofReal C₁ *
            (ENNReal.ofReal (κ / r) ^ 4 * (ENNReal.ofReal ((κ * r) ^ 2) * J1) +
              ENNReal.ofReal (r ^ 4) * (ENNReal.ofReal ((κ / r) ^ 2) ^ 4 *
                (ENNReal.ofReal ((κ * r) ^ 2) * J2)))) =
            ENNReal.ofReal C₁ * ((ENNReal.ofReal (κ * r) ^ 4 * (ENNReal.ofReal (κ / r) ^ 4 *
              ENNReal.ofReal ((κ * r) ^ 2))) * J1) +
            ENNReal.ofReal C₁ * ((ENNReal.ofReal (κ * r) ^ 4 * (ENNReal.ofReal (r ^ 4) *
              (ENNReal.ofReal ((κ / r) ^ 2) ^ 4 * ENNReal.ofReal ((κ * r) ^ 2)))) * J2) by ring,
          e3, e4]
        ring
    _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal K0 * J1 + ENNReal.ofReal K0 * J2) := by
        gcongr
        · exact hK 10 (by norm_num)
        · exact hK 14 (by norm_num)
    _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal K0 * (J0 + J1 + J2)) := by
        gcongr
        rw [mul_add, mul_add, add_assoc]
        exact le_add_left le_rfl

lemma alg3 {K0 : ℝ} (hK0 : 0 ≤ K0) {a b J0 J1 J2 E0 E1 E2 : ℝ≥0∞}
    (h0 : J0 = E0 ^ 4) (h1 : J1 = E1 ^ 4) (h2 : J2 = E2 ^ 4)
    (ha : a ^ 4 ≤ ENNReal.ofReal K0 * (J0 + J1 + J2))
    (hb : b ^ 4 ≤ ENNReal.ofReal K0 * (J0 + J1 + J2)) :
    a + b ≤ ENNReal.ofReal (2 * max 1 (3 * K0)) * (E0 + E1 + E2) := by
  have hK1 : 1 ≤ max 1 (3 * K0) := le_max_left _ _
  have hJS : J0 + J1 + J2 ≤ 3 * (E0 + E1 + E2) ^ 4 := by
    rw [h0, h1, h2]; exact sum_pow_four_le _ _ _
  have hfin : ∀ x : ℝ≥0∞, x ^ 4 ≤ ENNReal.ofReal K0 * (J0 + J1 + J2) →
      x ≤ ENNReal.ofReal (max 1 (3 * K0)) * (E0 + E1 + E2) := by
    intro x hx
    refine le_of_pow_four hK1 (hx.trans ?_)
    calc ENNReal.ofReal K0 * (J0 + J1 + J2) ≤ ENNReal.ofReal K0 * (3 * (E0 + E1 + E2) ^ 4) := by
          gcongr
      _ = ENNReal.ofReal (3 * K0) * (E0 + E1 + E2) ^ 4 := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
      _ ≤ ENNReal.ofReal (max 1 (3 * K0)) * (E0 + E1 + E2) ^ 4 := by
          gcongr
          exact le_max_right _ _
  calc a + b ≤ ENNReal.ofReal (max 1 (3 * K0)) * (E0 + E1 + E2) +
        ENNReal.ofReal (max 1 (3 * K0)) * (E0 + E1 + E2) := add_le_add (hfin _ ha) (hfin _ hb)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

end KRRM

open KRRM in
theorem enorm_add_enorm_le_eLpNorm_cylJet_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 2 v (ball 0 1 \ (Γ₀ : Set ℂ)) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖v z‖ₑ + ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ₑ ≤ ENNReal.ofReal C *
          (eLpNorm v 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y • iteratedFDeriv ℝ 1 v y) 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y ^ 2 • iteratedFDeriv ℝ 2 v y) 4
              (cylDiskMeasure Γ₀)) := by
  obtain ⟨κ, hκ1, hG⟩ := exists_ball_cylWeight_comparable Γ₀ hΓ₀
  obtain ⟨C₀, hC₀, hS₀⟩ := enorm_pow_four_le_lintegral_ball (E := ℂ)
  obtain ⟨C₁, hC₁, hS₁⟩ := enorm_pow_four_le_lintegral_ball (E := ℂ →L[ℝ] ℂ)
  have hκ0 : 0 ≤ κ := by linarith
  have hK00 : 0 ≤ (C₀ + C₁) * κ ^ 14 := by positivity
  have hpow : ∀ m : ℕ, m ≤ 14 → κ ^ m ≤ κ ^ 14 := fun m hm => pow_le_pow_right₀ hκ1 hm
  have kC0 : ∀ m : ℕ, m ≤ 14 → ENNReal.ofReal C₀ * ENNReal.ofReal (κ ^ m) ≤
      ENNReal.ofReal ((C₀ + C₁) * κ ^ 14) :=
    fun m hm => ofReal_mul_le hC₀ (mul_le_mul (by linarith) (hpow m hm) (by positivity)
      (by positivity))
  have kC1 : ∀ m : ℕ, m ≤ 14 → ENNReal.ofReal C₁ * ENNReal.ofReal (κ ^ m) ≤
      ENNReal.ofReal ((C₀ + C₁) * κ ^ 14) :=
    fun m hm => ofReal_mul_le hC₁ (mul_le_mul (by linarith) (hpow m hm) (by positivity)
      (by positivity))
  refine ⟨2 * max 1 (3 * ((C₀ + C₁) * κ ^ 14)), by positivity, fun v hv z hz => ?_⟩
  obtain ⟨c, r, hr, hzB, hB, hw⟩ := hG z hz
  have hBD : ball c r ⊆ ball 0 1 \ (Γ₀ : Set ℂ) := fun y hy => ⟨hB hy, fun hyΓ => by
    have := (hw y hy).1
    rw [cylWeight_eq_zero (Finset.mem_coe.1 hyΓ), mul_zero] at this
    linarith⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hv1 : ContDiffOn ℝ 1 v (ball c r) := (hv.of_le (by norm_num)).mono hBD
  have hv1' : ContDiffOn ℝ 1 (fderiv ℝ v) (ball c r) :=
    (hv.fderiv_of_isOpen hopen (by norm_num)).mono hBD
  have A0 := setLIntegral_le hr hκ0 hB hw v
  have A1 := setLIntegral_le hr hκ0 hB hw (fun y => cylWeight Γ₀ y • iteratedFDeriv ℝ 1 v y)
  have A2 := setLIntegral_le hr hκ0 hB hw (fun y => cylWeight Γ₀ y ^ 2 • iteratedFDeriv ℝ 2 v y)
  have P1 := setLIntegral_pow_le measurableSet_ball (f := fderiv ℝ v)
    (g := fun y => cylWeight Γ₀ y • iteratedFDeriv ℝ 1 v y)
    (fun y hy => norm_fderiv_le hr hκ0 (hw y hy).1 v) ENNReal.ofReal_ne_top
  have P2 := setLIntegral_pow_le measurableSet_ball (f := fderiv ℝ (fderiv ℝ v))
    (g := fun y => cylWeight Γ₀ y ^ 2 • iteratedFDeriv ℝ 2 v y)
    (fun y hy => norm_fderiv2_le hr hκ0 (hw y hy).1 v) ENNReal.ofReal_ne_top
  have p3 : ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ₑ ^ 4 ≤
      ENNReal.ofReal (κ * r) ^ 4 * ‖fderiv ℝ v z‖ₑ ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ bot_le (norm_wD_le hr hκ0 (hw z hzB).2 v) 4
  exact alg3 hK00 (eLp4 _ _).symm (eLp4 _ _).symm (eLp4 _ _).symm
    (alg1 hκ0 hr kC0 (hS₀ c r hr v hv1 z hzB) A0 (P1.trans (mul_le_mul_of_nonneg_left A1 (by positivity))))
    (alg2 hκ0 hr kC1 (hS₁ c r hr (fderiv ℝ v) hv1' z hzB) p3 (P1.trans (mul_le_mul_of_nonneg_left A1 (by positivity)))
      (P2.trans (mul_le_mul_of_nonneg_left A2 (by positivity))))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

theorem solution (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 2 v (ball 0 1 \ (Γ₀ : Set ℂ)) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖v z‖ₑ + ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ₑ ≤ ENNReal.ofReal C *
          (eLpNorm v 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y • iteratedFDeriv ℝ 1 v y) 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y ^ 2 • iteratedFDeriv ℝ 2 v y) 4
              (cylDiskMeasure Γ₀)) :=
  FiniteEnergyPlane.enorm_add_enorm_le_eLpNorm_cylJet_aux Γ₀ hΓ₀
