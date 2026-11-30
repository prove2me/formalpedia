-- Prove2me | Theorems.hex_00.hex_93.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_prod_X_sub_C_mem_subring
-- name    : Formalism.CohomologicalDescent.Symmetrization.coeff_prod_X_sub_C_mem_subring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:33:57.466957+00:00
-- url     : https://prove2.me/theorems/009393a0-0b32-51da-b4c7-f2064bb928dc
-- title:
--   Symmetrization: coeff prod X sub C mem subring
-- statement:
--   The Symmetrization construction uses the coeff prod X sub C mem subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1619-L1635
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1619-L1635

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.Symmetrization.coeff_prod_X_sub_C_mem_subring {A : Type*} [Ring A] (Sr : Subring A) : ∀ (n : ℕ) (x : Fin n → A), (∀ j, x j ∈ Sr) →
    ∀ a, (List.ofFn fun j => (X - C (x j) : A[X])).prod.coeff a ∈ Sr := by sorry
