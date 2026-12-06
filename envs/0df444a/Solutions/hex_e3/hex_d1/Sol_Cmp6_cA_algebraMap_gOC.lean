-- Prove2me | solution 1 for Cmp6.cA_algebraMap_gOC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:38.96002+00:00
-- url     : https://prove2.me/submissions/405c67be-b18f-4cae-91f3-d9382a42d4ca

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
import Theorems.hex_2e.hex_28.Thm_Cmp6_ainfMap_gOC
import Theorems.hex_48.hex_5c.Thm_Cmp6_cA_algebraMap
import Theorems.hex_73.hex_b5.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_algebraMap
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_93.hex_f4.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap



set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Formalism.BasicNotions.Loc (GQ)
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (g : GQ l) (w : Reformulated.AutPerF.Ainf l (OC l)) :
    cA l (Reformulated.AutPerF.Acris.map l (gOC l g) (algebraMap _ (Reformulated.AutPerF.Acris l (OC l)) w)) =
      ACris.galCris (Formalism.Per6.toBot g) (cA l (algebraMap _ (Reformulated.AutPerF.Acris l (OC l)) w)) := by
  rw [Reformulated.AutPerF.Acris.map_algebraMap, cA_algebraMap, cA_algebraMap, ainfMap_gOC,
    ← ACris.gal_smul_algebraMap, ACris.gal_smul_def]
end Cmp6
