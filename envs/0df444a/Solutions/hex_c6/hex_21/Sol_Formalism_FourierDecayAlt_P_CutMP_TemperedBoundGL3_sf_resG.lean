-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.sf_resG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:56:45.529447+00:00
-- url     : https://prove2.me/submissions/f63f8d50-e676-4c56-9b6d-48e98b7b938c

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx6_Dcell_succ
import Theorems.hex_f0.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_Dcell_zero
import Theorems.hex_5b.hex_61.Thm_Formalism_FourierDecayAlt_P_Qx6_resG_succ
import Theorems.hex_f6.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx6_resG_zero
import Theorems.hex_fd.hex_f8.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_Res
import Theorems.hex_b3.hex_18.Thm_Formalism_FourierDecayAlt_P_weyl_level_element_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
theorem _root_.solution {D : Set (Mx k r)} {F : Mx k r → E} (hF : SmoothLev k r 0 D F) (i : Fin (r + 1)) :
    SmoothFam k r i (Formalism.FourierDecayAlt.P.Qx6.UU (Formalism.FourierDecayAlt.P.Qx6.Dcell D i)) (resG k r i F) := by
  induction i using Fin.induction with
  | zero =>
    have e : resG k r 0 F = fun _ => F := by
      funext c g
      exact Formalism.FourierDecayAlt.P.Qx6.resG_zero F c g
    rw [e, Formalism.FourierDecayAlt.P.Qx6.Dcell_zero]
    exact Formalism.FourierDecayAlt.P.Qx6.sf_const_fam hF
  | succ l ih =>
    rw [Formalism.FourierDecayAlt.P.Qx6.resG_succ, Formalism.FourierDecayAlt.P.Qx6.Dcell_succ]
    exact Formalism.FourierDecayAlt.P.Qx6.sf_Res Formalism.FourierDecayAlt.P.weyl_level_element_properties l ih
end Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
