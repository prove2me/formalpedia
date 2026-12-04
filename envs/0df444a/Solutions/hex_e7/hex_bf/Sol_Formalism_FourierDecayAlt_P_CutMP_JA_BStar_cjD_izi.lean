-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_izi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:20.738949+00:00
-- url     : https://prove2.me/submissions/f2dcf691-a7be-4977-bc1c-9425868883d1

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_2d.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_extD
import Theorems.hex_3a.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_inv
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz
import Theorems.hex_01.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vzb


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
theorem _root_.solution (hTT : 0 ≤ P.TT) : cjD P ((DQ P).inv ((DQ P).x M.vz)) = (DQ P).inv ((DQ P).x M.vzb) :=
  extD P fun q => by simp only [evD_cjD, evD_inv P hTT, coordE_vz, coordE_vzb, map_inv₀]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
