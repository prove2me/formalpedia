-- Prove2me | Theorems.hex_22.hex_fd.Thm_Formalism_CohomologicalDescent_Symmetrization_list_prod_map_eq_of_perm_pairwise_commute
-- name    : Formalism.CohomologicalDescent.Symmetrization.list_prod_map_eq_of_perm_pairwise_commute
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:28.799067+00:00
-- url     : https://prove2.me/theorems/22fd60f8-58aa-5c36-85ea-98a03cb99b6c
-- title:
--   Symmetrization: list prod map eq of perm pairwise commute
-- statement:
--   The Symmetrization construction uses the list prod map eq of perm pairwise commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L725-L730
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L725-L730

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

theorem Formalism.CohomologicalDescent.Symmetrization.list_prod_map_eq_of_perm_pairwise_commute {A ι : Type*} [Monoid A] (φ : ι → A) (hφ : ∀ a b, Commute (φ a) (φ b))
    {l₁ l₂ : List ι} (h : l₁.Perm l₂) : (l₁.map φ).prod = (l₂.map φ).prod := by sorry
