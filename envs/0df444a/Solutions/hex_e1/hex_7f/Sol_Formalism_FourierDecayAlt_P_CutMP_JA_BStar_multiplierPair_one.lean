-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.multiplierPair_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:22:33.89521+00:00
-- url     : https://prove2.me/submissions/90ac71a2-6bd8-4c62-ae73-ba57e32aece2

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution : (DQ P).fnP 1 1 = 1 := by
  refine Prod.ext ?_ ?_
  · apply LinearMap.ext; intro x
    show (1 : (DQ P).R) * x = x
    rw [one_mul]
  · apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
    show (1 : (DQ P).R) * x = x
    rw [one_mul]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
