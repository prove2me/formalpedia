-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.z_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:22:28.085288+00:00
-- url     : https://prove2.me/submissions/684c8971-1f60-4c40-ac86-2ec3fc08cdaf

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_ad.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_ne
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz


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
variable {P}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (hTT : 0 ≤ P.TT) (q : Qp P.r P.TT) : q.1.2 ≠ 0 := by
  have := coordE_ne q.2 hTT (M.vz : M.Var P.r); rwa [coordE_vz] at this
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
