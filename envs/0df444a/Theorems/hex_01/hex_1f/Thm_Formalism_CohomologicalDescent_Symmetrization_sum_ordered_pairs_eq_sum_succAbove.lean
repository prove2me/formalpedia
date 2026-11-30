-- Prove2me | Theorems.hex_01.hex_1f.Thm_Formalism_CohomologicalDescent_Symmetrization_sum_ordered_pairs_eq_sum_succAbove
-- name    : Formalism.CohomologicalDescent.Symmetrization.sum_ordered_pairs_eq_sum_succAbove
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:17.786078+00:00
-- url     : https://prove2.me/theorems/011f7f7a-2649-4f5e-8142-56e27d141551
-- title:
--   Symmetrization: sum ordered pairs eq sum succ Above
-- statement:
--   The Symmetrization construction uses the sum ordered pairs eq sum succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L710-L723
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L710-L723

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

theorem Formalism.CohomologicalDescent.Symmetrization.sum_ordered_pairs_eq_sum_succAbove {G : Type*} [AddCommGroup G] (n : ℕ) (φ : Fin (n + 1) → Fin (n + 1) → G) :
    ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), (φ j l + φ l j) = ∑ s, ∑ t : Fin n, φ s (s.succAbove t) := by sorry
