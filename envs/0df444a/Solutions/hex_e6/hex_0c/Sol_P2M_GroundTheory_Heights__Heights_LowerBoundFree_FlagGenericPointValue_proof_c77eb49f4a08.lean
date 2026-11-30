-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_proof_c77eb49f4a08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:26:28.947583+00:00
-- url     : https://prove2.me/submissions/8af98966-f19e-4e87-94a3-c9a0951092af

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
import Theorems.hex_33.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_X_100733346768
import Theorems.hex_a2.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_C_5dbf76de93e7
import Theorems.hex_bc.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_mul_4cb3496249be
import Theorems.hex_be.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_sum_ee46069f27f6
import Theorems.hex_b6.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_prod_4d37c96823d6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
theorem _root_.solution : FlagGenericPointValue.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D Pl z x x' V V' hx hV j
  obtain ⟨k | q, t⟩ := j
  · exact valPoly_mul (valPoly_X _) (valPoly_C (hx _))
  · exact valPoly_mul (valPoly_X _) (valPoly_sum _ fun c _ =>
      valPoly_mul (valPoly_prod _ fun a _ => valPoly_X _) (valPoly_C (hV q t c)))
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
