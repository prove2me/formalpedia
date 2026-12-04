-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.kapRealiser_of_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:24:36.646056+00:00
-- url     : https://prove2.me/submissions/a652e2f4-ae36-4780-9691-9eb5070c4bbb

import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Theorems.hex_fb.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_kapRealiser_of
import Theorems.hex_70.hex_5a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumCompose_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
open Formalism.QuantumDeterminants
open scoped ComplexConjugate Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (hB : DatumBd) (hG : SSn.SSnGeom) (hR : KapRep) : KapRealiser :=
  kapRealiser_of (datumCompose_of hB) hG hR
end Formalism.FourierDecayAlt.P.CutMP.JA
