-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_tubeDeep_term_0355a045511e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T08:40:44.221891+00:00
-- url     : https://prove2.me/submissions/fe4e8d3e-15fb-49ed-a662-a201fc771e10

import Mathlib
import Definitions.hex_0f.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepMass
import Definitions.hex_1b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepRankOne
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_e0.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepWeightMass
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffTube
import Definitions.hex_70.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepMass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (hR : TubeDeepRankOne.Statement) {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    {A : Matrix (Fin (d + 1)) (Fin n) ℂ} {P : MvPolynomial (Fin (d + 1)) ℂ} {R : ℝ} {y : Fin (d + 1) → ℂ}
    {x : Fin n → ℂ} {s : (Fin (d + 1) → ℂ) → Fin n → ℂ} (hx : x ∈ fibre J A y) (hs : IsSheetAt J A x s)
    (hy : logAbsSq P y < -Real.exp 1) :
    |(Metric.closedBall 0 R).indicator (fun x => tubeWeight P (A *ᵥ x)) x *
        ReciprocityTheory.AnForm.maDens
          (fun k => vecCons (fun x => logAbsSq P (A *ᵥ x) ^ 2 / 2) (fun _ => euclPot) k ∘ s) y| =
      (Metric.closedBall (0 : Fin n → ℂ) R).indicator (fun _ => (1 : ℝ)) x *
        ∑ I : Fin d → Fin n, ‖deepJacDet P s I y‖ ^ 2 *
          ((2 / Real.pi) ^ (d + 1) * poincareDeepWeight (deepMap P s I y 0)) := by
  obtain ⟨U, hU, hxU, hsd, -, hsec, -⟩ := hs
  have hAx : A *ᵥ x = y := hx.2
  rw [hAx] at hxU
  have hP : eval y P ≠ 0 := by
    intro h0
    simp only [logAbsSq, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.log_zero] at hy
    linarith [Real.exp_pos 1]
  rw [hR n d A P U s y hU hxU hsd (fun y' hy' => (hsec y' hy').1) hP]
  have hw : ∀ I : Fin d → Fin n,
      poincareDeepWeight (deepMap P s I y 0) = (‖eval y P‖ ^ 2 * logAbsSq P y ^ 2)⁻¹ := by
    intro I
    simp only [deepMap, Matrix.cons_val_zero, poincareDeepWeight]
    exact if_pos hy
  have ht : tubeWeight P y = (logAbsSq P y ^ 2)⁻¹ :=
    if_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  simp only [hw]
  by_cases hxR : x ∈ Metric.closedBall (0 : Fin n → ℂ) R
  · rw [Set.indicator_of_mem hxR, Set.indicator_of_mem hxR, hAx, ht, one_mul]
    have hp : 0 < ‖eval y P‖ := norm_pos_iff.2 hP
    have hl : logAbsSq P y ≠ 0 := by linarith [Real.exp_pos 1]
    rw [abs_of_nonneg (by positivity), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    field_simp
  · simp [Set.indicator_of_notMem hxR]
end GroundTheory.Heights₂.Heights
