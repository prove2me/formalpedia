-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.fold_ckOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:08:52.829017+00:00
-- url     : https://prove2.me/submissions/5cb15192-29c0-4464-bdc0-07181493c7fb

import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Theorems.hex_4c.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_smoothness


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (s : ℂ) : ∀ (w : List C.Letter) (H : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) H →
    B.CkOn ⊤ (B.GV k r) (w.foldr (fun a G => s • Q.CV k r (a.2 : ℂ) G) H)
  | [], _, h => h
  | a :: w, H, h => Formalism.FourierDecayAlt.P.CutMP.ER.coefficient_vector_smoothness k r Wp Wq s (a.2 : ℂ) _ (solution s w H h)
end Formalism.FourierDecayAlt.P.CutBP
