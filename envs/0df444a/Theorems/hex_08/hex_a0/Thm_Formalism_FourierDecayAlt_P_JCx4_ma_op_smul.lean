-- Prove2me | Theorems.hex_08.hex_a0.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_smul
-- name    : Formalism.FourierDecayAlt.P.JCx4.ma_op_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:22:22.372041+00:00
-- url     : https://prove2.me/theorems/08a0415c-4f9f-5239-844f-9d31ce33435d
-- title:
--   JCx4: ma op smul
-- statement:
--   The JCx4 construction uses the ma op smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L112-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L112-L122

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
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
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}

theorem Formalism.FourierDecayAlt.P.JCx4.ma_op_smul {d o : ℕ} (a : ℂ) {Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)}
    (h : maOp Wp Wq d o Θ) : maOp Wp Wq d o (fun F g => a • Θ F g) := by sorry
