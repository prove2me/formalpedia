-- Prove2me | solution 1 for PositivityTheory.LocInh.inv_exists_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:37:09.227557+00:00
-- url     : https://prove2.me/submissions/da296d77-9839-4f05-a164-c49c689a209f

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Theorems.hex_46.hex_fb.Thm_PositivityTheory_LocInh_inv_away_range
import Theorems.hex_3f.hex_b2.Thm_PositivityTheory_LocInh_inv_map_frac
import Theorems.hex_44.hex_a2.Thm_PositivityTheory_LocInh_invPlusD_algebraMap
import Theorems.hex_28.hex_c5.Thm_PositivityTheory_LocInh_bcris_surj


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
theorem _root_.solution (b : Per6.Bcris l) : ∃ (n : ℕ) (y : ACris.BCrisPlus ℂ_[l] l),
    invPlusD l y = cD l (Per6.tA l) ^ n * ιCD l b := by
  obtain ⟨m, n, y, h⟩ := bcris_surj b
  exact ⟨n, inv_away_range (invPlusD l) (cD l) invPlusD_algebraMap (inv_map_frac (ιCD_fac l) h)⟩
end PositivityTheory.LocInh
