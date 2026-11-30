-- Prove2me | Theorems.hex_0e.hex_20.Thm_PI_EntAtD_W_Br_bal_up
-- name    : PI.EntAtD.W.Br.bal_up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:17.230248+00:00
-- url     : https://prove2.me/theorems/0e20c225-9d2a-52fa-acfd-6d19cdc97fc5
-- title:
--   Br: bal up
-- statement:
--   The Br construction uses the bal up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L117-L125

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]

theorem PI.EntAtD.W.Br.bal_up (n n' : H → ℕ) (t : H) (hn : ∀ s, n s = n' s + if s = t then 1 else 0) (a : Fin N0)
    (b : Fin N1) (k : ZV H N0 N1 →₀ ℕ) : Bal N0 N1 n (up k t a b) ↔ Bal N0 N1 n' k := by sorry
