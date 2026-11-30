-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.guichard_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:42.965956+00:00
-- url     : https://prove2.me/submissions/bafdab3c-8c29-46c0-8249-c7faea99fd99

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_c3.hex_6f.Thm_GlobalTheory_RealPeriodCocycle_hurwitz_add_one
import Theorems.hex_84.hex_bd.Thm_GlobalTheory_RealPeriodCocycle_summable_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution {α : ℂ → ℂ} (hα : Differentiable ℂ α) (z : ℂ) :
    guichard α (z + 1) = guichard α z + α z := by
  have h := (summable_term hα z).hasSum.add (Complex.hasSum_taylorSeries_of_entire hα 0 z)
  refine HasSum.tsum_eq ?_
  have e : (fun n : ℕ => iteratedDeriv n α 0 * hurwitz n (z + 1)) = fun n : ℕ =>
      iteratedDeriv n α 0 * hurwitz n z +
        (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n α 0 := by
    funext n
    rw [hurwitz_add_one]
    simp only [smul_eq_mul, sub_zero]
    ring
  rw [e]
  exact h
end GlobalTheory.RealPeriodCocycle
