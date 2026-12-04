-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.h_zero_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:39:23.084281+00:00
-- url     : https://prove2.me/submissions/aa6c1940-8402-4de0-a44a-715295e8e7f7

import Mathlib
import Definitions.hex_d6.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfC
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Theorems.hex_de.hex_6f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution {c : (D.s.atP p).Ep} (hc : IsUnit c) {w y : Vp D p}
    (h : (locH Z p).h w (c • y) = 0) : (locH Z p).h w y = 0 := by
  rw [h_smul_right] at h
  exact (hc.map (Z.M p).L.cj).mul_right_eq_zero.1 h
end Formalism.L2.SG.Pf.ScalarFramePf
