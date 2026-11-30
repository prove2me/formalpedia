-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.hwv_lowering_span_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:18:32.213661+00:00
-- url     : https://prove2.me/submissions/bb625fa5-7af3-40c8-8f8e-3092e66db976

import Theorems.hex_9d.hex_d9.Thm_P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531
import Definitions.hex_e1.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
import Definitions.hex_19.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HwvLoweringSpanLower
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableOperator
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (mu : Fin n → ℤ) {a b : Fin n} (hab : b < a) {x : V}
    (hx : x ∈ hwvLoweringSpan E mu) : E a b x ∈ hwvLoweringSpan E mu := by
  first | exact _root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 .. | (apply _root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 <;> assumption) | (intros; apply _root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 <;> assumption) | (intros; apply @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 <;> first | assumption | infer_instance) | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› E mu a b hab x hx | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› E mu a b hab x | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› E mu a b hab | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› E mu a b | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› E mu a | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› E mu | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› E | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› ‹_› | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› ‹_› | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V ‹_› | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K V | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n K | exact @_root_.P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531 n
end Formalism.MainNotions.G.GLWeightTheory
