-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_abstract_projector_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:26.441292+00:00
-- url     : https://prove2.me/submissions/8d803468-0dc3-4e9e-b19f-8012cf367b16

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_da.hex_f5.Thm_Formalism_MainNotions_BridgeLemma_abstract_projector_statements_hold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Formalism.MainNotions.PlaceDegreeData.FamilyAbstractProjectorEveryMember Fm := by
  unfold Formalism.MainNotions.PlaceDegreeData.FamilyAbstractProjectorEveryMember
  intro x i
  exact abstract_projector_statements_hold _
end Formalism.MainNotions.BridgeLemma
