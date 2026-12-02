-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.at_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:11.081156+00:00
-- url     : https://prove2.me/submissions/e00f4d36-d2f7-4990-b337-e70a4bf45ab2

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
import Theorems.hex_ed.hex_ce.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_extendHalfPlane_coe_point
import Theorems.hex_a3.hex_77.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_cont_of_hol
import Theorems.hex_c0.hex_07.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_integ
import Theorems.hex_8a.hex_ac.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_disc
import Theorems.hex_51.hex_9d.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_pt_eq
import Theorems.hex_14.hex_7f.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_mv
import Theorems.hex_d6.hex_bf.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_radial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution (B1b' : B1b) (B1c' : B1c) (B2' : B2) (B6' : B6) {k : ℕ} (hk : 4 ≤ k) {f : P → ℂ}
    (hf : Hol1 f) {C : ℝ} (hC : ∀ z : P, ‖f z‖ * |z.1.im| ^ ((k : ℝ) / 2) ≤ C) :
    ∫ w, q1 k iP w * f w = f iP := by
  have hint := integ B1b' B1c' B6' hk (cont_of_hol hf) hC iP
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hvan : ∀ w : P, w.1.im < 0 → q1 (m + 2) iP w * f w = 0 := by
    intro w hw
    have : ¬ (0 < iP.1.im * w.1.im) := by
      show ¬ (0 < Complex.I.im * w.1.im)
      rw [Complex.I_im, one_mul, not_lt]; exact hw.le
    unfold q1
    rw [if_neg this, zero_mul]
  obtain ⟨hIO, heq⟩ := B2' (fun w => q1 (m + 2) iP w * f w) hvan hint
  rw [heq]
  have hS : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hpt : Set.EqOn (fun p : ℝ × ℝ => ((4 * p.1 / (1 - p.1 ^ 2) ^ 2 : ℝ) : ℂ) *
        ext1 (fun w => q1 (m + 2) iP w * f w)
          (Complex.I * (1 + circleMap 0 p.1 p.2) / (1 - circleMap 0 p.1 p.2)))
      (fun p : ℝ × ℝ => ((((m : ℝ) + 1) / π * p.1 * (1 - p.1 ^ 2) ^ m : ℝ) : ℂ) *
        (ext1 f (Complex.I * (1 + circleMap 0 p.1 p.2) / (1 - circleMap 0 p.1 p.2)) /
          (1 - circleMap 0 p.1 p.2) ^ (m + 2)))
      (Set.Ioo 0 1 ×ˢ Set.Ioo (-π) π) := by
    intro p hp
    exact pt_eq f m hp.1.1 hp.1.2
  rw [setIntegral_congr_fun hS hpt]
  have hI2 := hIO.congr_fun hpt hS
  rw [Measure.volume_eq_prod] at hI2 ⊢
  rw [setIntegral_prod _ hI2]
  dsimp only
  have hGd : DifferentiableOn ℂ
      (fun s : ℂ => ext1 f (Complex.I * (1 + s) / (1 - s)) / (1 - s) ^ (m + 2)) (Metric.ball 0 1) := by
    have hU : IsOpen {t : ℂ | t.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    have hw : DifferentiableOn ℂ (fun s : ℂ => Complex.I * (1 + s) / (1 - s)) (Metric.ball 0 1) := by
      intro s hs
      rw [mem_ball_zero_iff] at hs
      exact (DifferentiableAt.div (by fun_prop) (by fun_prop) (disc s hs).1).differentiableWithinAt
    have hmaps : Set.MapsTo (fun s : ℂ => Complex.I * (1 + s) / (1 - s)) (Metric.ball 0 1)
        {t : ℂ | t.im ≠ 0} := by
      intro s hs
      rw [mem_ball_zero_iff] at hs
      exact (disc s hs).2.ne'
    refine (hf.comp hw hmaps).div ?_ ?_
    · intro s _; exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (1 - s) ^ (m + 2)) s).differentiableWithinAt
    · intro s hs
      rw [mem_ball_zero_iff] at hs
      exact pow_ne_zero _ (disc s hs).1
  have hG0 : (fun s : ℂ => ext1 f (Complex.I * (1 + s) / (1 - s)) / (1 - s) ^ (m + 2)) 0 = f iP := by
    simp only [add_zero, sub_zero, mul_one, div_one, one_pow]
    exact extendHalfPlane_coe_point f iP
  have hin : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∫ θ in Set.Ioo (-π) π,
      ((((m : ℝ) + 1) / π * r * (1 - r ^ 2) ^ m : ℝ) : ℂ) *
        (ext1 f (Complex.I * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)) /
          (1 - circleMap 0 r θ) ^ (m + 2)) =
      ((((m : ℝ) + 1) / π * r * (1 - r ^ 2) ^ m : ℝ) : ℂ) * (2 * (π : ℂ) * f iP) := by
    intro r hr
    rw [integral_const_mul, ← hG0]
    congr 1
    refine mv (G := fun s : ℂ => ext1 f (Complex.I * (1 + s) / (1 - s)) / (1 - s) ^ (m + 2)) hr.1 ?_
    refine (hGd.mono ?_).diffContOnCl
    rw [closure_ball 0 hr.1.ne']
    exact Metric.closedBall_subset_ball hr.2
  rw [setIntegral_congr_fun measurableSet_Ioo hin, integral_mul_const, integral_complex_ofReal, radial]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
end UpperTheory.Esk.ReproducingFormulaLemmas
