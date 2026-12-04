-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_op_Top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:45:56.746066+00:00
-- url     : https://prove2.me/submissions/ff3dc2d6-81cf-4758-bf2b-588a9d253093

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_46.hex_25.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_congr
import Theorems.hex_51.hex_03.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_mono
import Theorems.hex_67.hex_a7.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_id
import Theorems.hex_96.hex_70.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_add
import Theorems.hex_08.hex_a0.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_smul
import Theorems.hex_72.hex_1f.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_ite
import Theorems.hex_e7.hex_59.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_EH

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
theorem _root_.solution (u : ℂ) (a b : Fin (2 * r + k + 1)) : maOp Wp Wq 0 1 (Top (Q.EH k r) u a b) := by
  have h1 : maOp Wp Wq 0 1 (fun (F : Mat k r → (Wq →L[ℂ] Wp)) g => if a = b then u • F g else 0) :=
    ma_op_ite (a = b) (fun _ => ma_op_mono le_rfl zero_le_one (ma_op_smul u ma_op_id))
  exact ma_op_congr (ma_op_add h1 (ma_op_EH a b)) (fun F => rfl)
end Formalism.FourierDecayAlt.P.JCx4
