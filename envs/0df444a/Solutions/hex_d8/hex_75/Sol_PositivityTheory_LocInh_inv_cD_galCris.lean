-- Prove2me | solution 1 for PositivityTheory.LocInh.inv_cD_galCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:58.062991+00:00
-- url     : https://prove2.me/submissions/3c9a79f0-81cb-4063-84b7-5225b67c9f65

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_b4.hex_7e.Thm_GroundTheory_PAdicHodge_ACris_iota_gal_smul
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (g : GQ l) (x : ACris.ACris ℂ_[l] l) :
    cD l (ACris.galCris (Per6.toBot g) x) = Per6.σD g (cD l x) := by
  rw [cD_apply, cD_apply, ← ACris.gal_smul_def, ACris.iota_gal_smul]
  exact (galBdRField_algebraMap _ _).symm
end PositivityTheory.LocInh
