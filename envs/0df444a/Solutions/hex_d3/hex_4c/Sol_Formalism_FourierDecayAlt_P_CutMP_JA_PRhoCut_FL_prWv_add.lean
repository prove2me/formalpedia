-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.prWv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:10:51.013347+00:00
-- url     : https://prove2.me/submissions/a620ce14-b2ad-4d40-ace0-d9029f05898c

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Theorems.hex_57.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_blockProjection_add
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_left__13aa38a1a87a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
theorem _root_.solution (z x y : Fin (2 * r + k + 1) → ℂ) :
    SSn.prWv k r z (x + y) = SSn.prWv k r z x + SSn.prWv k r z y := by
  unfold SSn.prWv
  rw [blockProjection_add, P.Qx8.herm_add_left', add_div, add_smul]
  abel
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
