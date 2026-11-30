-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.InvEigA.charpoly_eq_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:14:10.74387+00:00
-- url     : https://prove2.me/submissions/4e325ffc-af69-43ab-8101-560376924db2

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_d2.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
import Theorems.hex_51.hex_b2.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_mw_GV
import Theorems.hex_31.hex_d6.Thm_Formalism_FourierDecayAlt_P_PBG_inv_GV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEigA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
variable {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r}
namespace Formalism.FourierDecayAlt.P.CutMP.InvEigA
theorem _root_.solution (hw : w ∈ UWset k r z') (hm : m ∈ Nset k r) :
    (m * w)⁻¹ = Hpk k r * (m * w)ᴴ * Hpk k r := Formalism.FourierDecayAlt.P.PBG.inv_GV (mw_GV hw hm)
end Formalism.FourierDecayAlt.P.CutMP.InvEigA
