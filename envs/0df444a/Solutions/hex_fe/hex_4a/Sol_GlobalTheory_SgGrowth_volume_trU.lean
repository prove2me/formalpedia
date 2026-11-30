-- Prove2me | solution 1 for GlobalTheory.SgGrowth.volume_trU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:12.698704+00:00
-- url     : https://prove2.me/submissions/e847f6ec-64f2-4cbb-9808-8c657e3b9d17

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Theorems.hex_47.hex_a0.Thm_GlobalTheory_SgGrowth_measurePreserving_rmulM
import Theorems.hex_46.hex_17.Thm_GlobalTheory_SgGrowth_isOpen_nbhdU
import Theorems.hex_d9.hex_88.Thm_GlobalTheory_SgInf_isClosedSub_GG
import Theorems.hex_51.hex_c4.Thm_GlobalTheory_SgInf_norm_det_of_mem_GG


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
attribute [local instance] isAddHaarMeasure_volume_Mt
namespace GlobalTheory.SgGrowth
theorem _root_.solution {h : Mat k r} (hh : h ∈ GG k r) : volume (trU h) = volume (nbhdU k r) :=
  (measurePreserving_rmulM (norm_det_of_mem_GG (isClosedSub_GG.2.2.2.2 h hh))).measure_preimage
    isOpen_nbhdU.measurableSet.nullMeasurableSet
end GlobalTheory.SgGrowth
