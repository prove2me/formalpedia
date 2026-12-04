-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_S_tL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:12:53.148834+00:00
-- url     : https://prove2.me/submissions/d28d495b-d78b-45e1-94cf-59a7784df985

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_46.hex_25.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_congr
import Theorems.hex_51.hex_03.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_mono
import Theorems.hex_08.hex_a0.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_smul
import Theorems.hex_5d.hex_2d.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_tL
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (s Y : ℂ) (a b : Fin 2) :
    maS (Wp := Wp) (Wq := Wq) 1 ((fun f => s • Q.tL k r z z' 0 Y a b f : D.Op (Mat k r → (Wq →L[ℂ] Wp)))) := by
  exact ma_op_congr (ma_op_mono (by norm_num) (le_of_eq (Nat.mul_one _).symm)
    (ma_op_smul s (ma_op_tL z z' Y a b))) (fun F => rfl)
end Formalism.FourierDecayAlt.P.JCx4
