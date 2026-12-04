-- Prove2me | Theorems.hex_19.hex_cd.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_dirv_norm
-- name    : Formalism.FourierDecayAlt.P.JCx4.mb_dirv_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:24.708771+00:00
-- url     : https://prove2.me/theorems/19cda98b-8fb5-5e5a-b217-110647896502
-- title:
--   JCx4: mb dirv norm
-- statement:
--   The JCx4 construction uses the mb dirv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L458-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L458-L469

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
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.JCx4.mb_dirv_norm (x : Bool × Mat k r) (hx : ‖x.2‖ ≤ 1) (g : Mat k r) :
    ‖dirv x g‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * ‖g‖ := by sorry
