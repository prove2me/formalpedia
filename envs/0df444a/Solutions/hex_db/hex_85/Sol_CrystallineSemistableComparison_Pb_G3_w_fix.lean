-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.w_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:51.864207+00:00
-- url     : https://prove2.me/submissions/d239ddaa-0b49-43f7-855d-5bfb9fdc8edf

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_43.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_WFixAlg
import Definitions.hex_05.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_NormLLtOne
import Theorems.hex_0e.hex_7b.Thm_CrystallineSemistableComparison_Pb_G3_tilt_fix
import Theorems.hex_0f.hex_b4.Thm_CrystallineSemistableComparison_Pb_G3_alg_pow
import Theorems.hex_73.hex_b5.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_algebraMap
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_93.hex_f4.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] (g : K.fixingSubgroup) (w : WittVector l r.k) :
    (per l K).σA g (r.w w) = r.w w := by
  change ACris.galCris (IntermediateField.fixingSubgroupEquiv K g) ((algebraMap (Ainf l) (Acris l)) (WittVector.map r.s w)) =
    (algebraMap (Ainf l) (Acris l)) (WittVector.map r.s w)
  rw [← ACris.gal_smul_def, ACris.gal_smul_algebraMap, AInf.gal_smul_def]
  congr 1
  change WittVector.map _ (WittVector.map r.s w) = _
  ext n
  rw [WittVector.map_coeff, WittVector.map_coeff]
  obtain ⟨f, hf, hc⟩ := alg_pow r (w.coeff n)
  exact tilt_fix r _ _ f hf hc
end CrystallineSemistableComparison.Pb.G3
