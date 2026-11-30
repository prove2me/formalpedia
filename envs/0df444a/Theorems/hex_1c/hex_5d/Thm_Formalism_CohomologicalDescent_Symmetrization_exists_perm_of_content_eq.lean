-- Prove2me | Theorems.hex_1c.hex_5d.Thm_Formalism_CohomologicalDescent_Symmetrization_exists_perm_of_content_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.exists_perm_of_content_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:28.373061+00:00
-- url     : https://prove2.me/theorems/1c5d7b44-86f5-5aef-9b62-92e1eeb107ba
-- title:
--   Symmetrization: exists perm of content eq
-- statement:
--   The Symmetrization construction uses the exists perm of content eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1408-L1415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1408-L1415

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {ι : Type*} {n : ℕ}
variable [DecidableEq ι]

theorem Formalism.CohomologicalDescent.Symmetrization.exists_perm_of_content_eq (g g' : Fin n → ι) (h : cont g = cont g') : ∃ σ : Equiv.Perm (Fin n), g ∘ σ = g' := by sorry
