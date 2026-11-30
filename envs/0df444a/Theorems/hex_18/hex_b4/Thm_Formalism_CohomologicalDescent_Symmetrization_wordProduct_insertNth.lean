-- Prove2me | Theorems.hex_18.hex_b4.Thm_Formalism_CohomologicalDescent_Symmetrization_wordProduct_insertNth
-- name    : Formalism.CohomologicalDescent.Symmetrization.wordProduct_insertNth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:22.616091+00:00
-- url     : https://prove2.me/theorems/18b40068-9dfd-4990-9b30-bae19d09543e
-- title:
--   Symmetrization: word Product insert Nth
-- statement:
--   The Symmetrization construction uses the word Product insert Nth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L804-L818
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L804-L818

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.wordProduct_insertNth : ∀ (n : ℕ) (j : Fin (n + 1)) (v : R × P) (g : Fin n → R × P),
    S.Fw (j.insertNth v g : Fin (n + 1) → R × P) = S.f v * S.Fw g := by sorry
