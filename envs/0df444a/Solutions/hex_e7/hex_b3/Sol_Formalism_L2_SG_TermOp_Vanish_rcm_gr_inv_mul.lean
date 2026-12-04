-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.rcm_gr_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:44:50.234863+00:00
-- url     : https://prove2.me/submissions/c7bff89c-cade-4871-9e4f-c9ccc1f99745

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Theorems.hex_8c.hex_93.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_gr_mul
import Theorems.hex_6e.hex_19.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_gr_one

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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism.L2.SG.Full
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (M : GL (Fin X.B.I.n) X.B.I.E) :
    Gr X (↑M⁻¹ : Matrix _ _ _) * Gr X (M : Matrix _ _ _) = 1 := by
  rw [rcm_gr_mul, Units.inv_mul, rcm_gr_one]
end Formalism.L2.SG.TermOp.Vanish
