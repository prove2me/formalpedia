-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.multiplierPair_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:15:09.75914+00:00
-- url     : https://prove2.me/submissions/48b08e8c-ee0e-4322-8b79-42b9d13f7d09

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
theorem _root_.solution (f fb g gb : (DQ P).R) :
    (DQ P).fnP f fb * (DQ P).fnP g gb = (DQ P).fnP (f * g) (fb * gb) := by
  refine Prod.ext ?_ ?_
  · apply LinearMap.ext; intro x
    show f * (g * x) = f * g * x
    rw [mul_assoc]
  · apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
    show gb * (fb * x) = fb * gb * x
    ring
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
