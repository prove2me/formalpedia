-- Prove2me | Theorems.hex_08.hex_48.Thm_Formalism_CohomologicalDescent_Symmetrization_permFirst_apply
-- name    : Formalism.CohomologicalDescent.Symmetrization.permFirst_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:18.15686+00:00
-- url     : https://prove2.me/theorems/0848107e-d559-54d9-acca-516794e14551
-- title:
--   Symmetrization: perm First apply
-- statement:
--   The Symmetrization construction uses the perm First apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L272-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L272-L273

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.permFirst_apply (σ : Equiv.Perm (Fin n)) (z : Tens R P M n) (g : Fin n → R × P) :
    permX k σ z g = z (fun s => ((g s).1, (g (σ s)).2)) := by sorry
