-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dc_aeval_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:31:33.35626+00:00
-- url     : https://prove2.me/submissions/7e04c882-ed04-4091-bd33-0a4a86150407

import Theorems.hex_ee.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_Qj10_dc_aeval_intertwine__1507d8f6c6fe
import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
import Definitions.hex_d4.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwine
import Definitions.hex_5d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {Y Z : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (ψ : Y →ₗ[ℂ] Z) (A : Module.End ℂ Y) (B : Module.End ℂ Z) (h : ∀ y, ψ (A y) = B (ψ y)) (p : ℂ[X])
    (y : Y) : ψ (aeval A p y) = aeval B p (ψ y) := by
  first | exact _root_.P2M_UpperTheory_Reformulated_B_Qj10_dc_aeval_intertwine__1507d8f6c6fe .. | (apply _root_.P2M_UpperTheory_Reformulated_B_Qj10_dc_aeval_intertwine__1507d8f6c6fe <;> assumption) | (intros; apply _root_.P2M_UpperTheory_Reformulated_B_Qj10_dc_aeval_intertwine__1507d8f6c6fe <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qj10_dc_aeval_intertwine__1507d8f6c6fe <;> assumption) | (intros; apply @_root_.P2M_UpperTheory_Reformulated_B_Qj10_dc_aeval_intertwine__1507d8f6c6fe <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qj10_dc_aeval_intertwine__1507d8f6c6fe <;> first | assumption | infer_instance)
end ReciprocityTheory.ChartRestriction.DS
