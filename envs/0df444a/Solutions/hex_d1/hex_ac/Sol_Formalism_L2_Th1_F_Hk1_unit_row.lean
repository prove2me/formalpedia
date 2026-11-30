-- Prove2me | solution 1 for Formalism.L2.Th1.F.Hk1.unit_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:22:31.055171+00:00
-- url     : https://prove2.me/submissions/cb91c7e7-d7f9-4494-8795-f5ff6598d3f2

import Definitions.hex_10.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HkRowIntegral
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Theorems.hex_42.hex_e7.Thm_Formalism_L2_Th1_F_Hk1_hk_unit
import Theorems.hex_3d.hex_46.Thm_Formalism_L2_Th1_F_Hk1_integrable_J
import Theorems.hex_ce.hex_8e.Thm_Formalism_L2_Th1_F_Hk1_integrable_odd
import Theorems.hex_fb.hex_a7.Thm_Formalism_L2_Th1_F_Hk1_integral_odd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.Hk1
namespace Formalism.L2.Th1.F.Hk1
theorem _root_.solution (s ε : ℝ) (hs : 0 ≤ s) (hε : ε ^ 2 = 1) :
    Integrable (fun t : ℝ => hk s ((t : ℂ) + (ε : ℂ) * Complex.I)) ∧
    ∫ t : ℝ, hk s ((t : ℂ) + (ε : ℂ) * Complex.I) = ((hkJ (1 + s) - 2 * hkJ (2 + s) : ℝ) : ℂ) := by
  have e : (fun t : ℝ => hk s ((t : ℂ) + (ε : ℂ) * Complex.I)) = fun t : ℝ =>
      (((1 + t ^ 2) ^ (-(1 + s)) - 2 * (1 + t ^ 2) ^ (-(2 + s)) : ℝ) : ℂ)
        - 2 * ε * Complex.I * ((t * (1 + t ^ 2) ^ (-(2 + s)) : ℝ) : ℂ) :=
    funext fun t => hk_unit s t ε hε
  have i1 := integrable_J (1 + s) (by linarith)
  have i2 := (integrable_J (2 + s) (by linarith)).const_mul 2
  have iR : Integrable (fun t : ℝ =>
      (((1 + t ^ 2) ^ (-(1 + s)) - 2 * (1 + t ^ 2) ^ (-(2 + s)) : ℝ) : ℂ)) :=
    (i1.sub i2).ofReal (𝕜 := ℂ)
  have iO : Integrable (fun t : ℝ =>
      2 * (ε : ℂ) * Complex.I * ((t * (1 + t ^ 2) ^ (-(2 + s)) : ℝ) : ℂ)) :=
    ((integrable_odd s hs).ofReal (𝕜 := ℂ)).const_mul (2 * ε * Complex.I)
  rw [e]
  refine ⟨iR.sub iO, ?_⟩
  rw [integral_sub iR iO, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, integral_odd,
    integral_sub i1 i2, integral_const_mul]
  simp [hkJ]
end Formalism.L2.Th1.F.Hk1
