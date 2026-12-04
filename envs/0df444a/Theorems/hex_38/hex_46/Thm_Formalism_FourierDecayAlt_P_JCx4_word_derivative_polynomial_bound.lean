-- Prove2me | Theorems.hex_38.hex_46.Thm_Formalism_FourierDecayAlt_P_JCx4_word_derivative_polynomial_bound
-- name    : Formalism.FourierDecayAlt.P.JCx4.word_derivative_polynomial_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:36.956099+00:00
-- url     : https://prove2.me/theorems/3846540a-9d05-5eef-9388-126467e0e4cd
-- title:
--   JCx4: word derivative polynomial bound
-- statement:
--   The JCx4 construction uses the word derivative polynomial bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L562-L633
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L562-L633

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

theorem Formalism.FourierDecayAlt.P.JCx4.word_derivative_polynomial_bound (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Bool × Mat k r), (∀ x ∈ w, ‖x.2‖ ≤ 1) →
    w.length ≤ N → ∀ F : mbV k r → E, ContDiff ℝ ((N : ℕ∞) : WithTop ℕ∞) F → ∀ g : mbV k r,
      ‖mb_DwV w F g‖ ≤ C * (1 + ‖g‖) ^ N * ∑ i ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ i F g‖ := by sorry
