-- Prove2me | solution 1 for LateralTheory.KummerTheory.LHCut.locCone_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:22.813668+00:00
-- url     : https://prove2.me/submissions/4dc0fd62-9c9d-4a06-982f-070da8d363a9

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_5f.hex_88.Def_Development_EtaleCohomology_KummerTheory_EtaleLerayHirschConeSourceComponentVanishesAfter
import Theorems.hex_b2.hex_ea.Thm_LateralTheory_KummerTheory_LHCut_etale_leray_hirsch_cone_cycle_locally_bounded_boundary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
namespace LateralTheory.KummerTheory.LHCut
theorem _root_.solution (hD : Dict) (hL : LhSec) (hA : ConeAlg) : LocCone := by
  intro q X S p i r c γ hc M N j hK hC U x hx u
  exact etale_leray_hirsch_cone_cycle_locally_bounded_boundary hD hL hA q p i r c γ hc M N (j - 1) j (by omega) hK hC U x hx u
end LateralTheory.KummerTheory.LHCut
