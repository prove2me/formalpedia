-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_op_EH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:04:56.880149+00:00
-- url     : https://prove2.me/submissions/6a482da9-9ab9-445c-a4bc-b7338a0a6425

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_46.hex_25.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_congr
import Theorems.hex_96.hex_70.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_add
import Theorems.hex_08.hex_a0.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_smul
import Theorems.hex_e9.hex_88.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_RdV
import Theorems.hex_de.hex_42.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_Xa_unit
import Theorems.hex_6e.hex_7a.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_Xb_unit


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
theorem _root_.solution (a b : Fin (2 * r + k + 1)) : maOp Wp Wq 0 1 (Q.EH k r a b) :=
  ma_op_congr (ma_op_add (ma_op_RdV (Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.Xa_unit a b))
    (ma_op_smul Complex.I (ma_op_RdV (Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.Xb_unit a b)))) (fun _ => rfl)
end Formalism.FourierDecayAlt.P.JCx4
