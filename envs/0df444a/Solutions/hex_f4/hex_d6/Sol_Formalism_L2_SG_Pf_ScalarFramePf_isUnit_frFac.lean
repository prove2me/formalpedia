-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.isUnit_frFac
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T20:54:45.110154+00:00
-- url     : https://prove2.me/submissions/b8103c37-fcb9-4d93-8746-fd19a4dfbdac

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Theorems.hex_60.hex_c8.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_unit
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
variable {D : D7}
theorem solution (Z : LocDat D) (p : PlF D) (a : Fin (D.R.rS + 1)) : IsUnit (frFac Z.δ p a) := by
  exact Formalism.L2.SG.Pf.BBTie.bt_frFac_unit Z p a
