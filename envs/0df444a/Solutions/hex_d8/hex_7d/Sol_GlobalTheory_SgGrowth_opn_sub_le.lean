-- Prove2me | solution 1 for GlobalTheory.SgGrowth.opn_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:11:00.698405+00:00
-- url     : https://prove2.me/submissions/50b4384b-2fb7-45a5-ae0e-fe5cad14c41c

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}
namespace GlobalTheory.SgGrowth
theorem _root_.solution (a b : Mat k r) : opn (a - b) ≤ opn a + opn b := by
  unfold opn; rw [map_sub]; exact norm_sub_le _ _
end GlobalTheory.SgGrowth
