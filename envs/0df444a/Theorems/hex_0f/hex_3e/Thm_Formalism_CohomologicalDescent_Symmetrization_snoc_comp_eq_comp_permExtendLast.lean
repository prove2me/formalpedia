-- Prove2me | Theorems.hex_0f.hex_3e.Thm_Formalism_CohomologicalDescent_Symmetrization_snoc_comp_eq_comp_permExtendLast
-- name    : Formalism.CohomologicalDescent.Symmetrization.snoc_comp_eq_comp_permExtendLast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:08.226859+00:00
-- url     : https://prove2.me/theorems/0f3ec9a3-f007-5d5f-b499-c8968a48670b
-- title:
--   Symmetrization: snoc comp eq comp perm Extend Last
-- statement:
--   The Symmetrization construction uses the snoc comp eq comp perm Extend Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1287-L1292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1287-L1292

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.Symmetrization.snoc_comp_eq_comp_permExtendLast {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) (g : Fin n → α) (v : α) :
    (Fin.snoc (g ∘ σ) v : Fin (n + 1) → α) = (Fin.snoc g v : Fin (n + 1) → α) ∘ permExtendLast σ := by sorry
