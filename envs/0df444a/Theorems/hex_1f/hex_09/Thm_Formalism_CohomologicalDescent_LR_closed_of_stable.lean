-- Prove2me | Theorems.hex_1f.hex_09.Thm_Formalism_CohomologicalDescent_LR_closed_of_stable
-- name    : Formalism.CohomologicalDescent.LR.closed_of_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:47:04.504356+00:00
-- url     : https://prove2.me/theorems/1f09f6e6-1584-5c39-ae65-b43121be2902
-- title:
--   LR: closed of stable
-- statement:
--   The LR construction uses the closed of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L129-L137

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem Formalism.CohomologicalDescent.LR.closed_of_stable (p q w : ℕ) (lam2 : Fin q → ℕ) (U : Submodule ℚ (VQ p q w lam2))
    (hU : ∀ a b, ∀ x ∈ U, EV p q w lam2 a b x ∈ U) :
    RowDivClosed (U.map (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype) := by sorry
