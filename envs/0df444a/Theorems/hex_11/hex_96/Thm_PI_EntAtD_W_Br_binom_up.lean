-- Prove2me | Theorems.hex_11.hex_96.Thm_PI_EntAtD_W_Br_binom_up
-- name    : PI.EntAtD.W.Br.binom_up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:18.649361+00:00
-- url     : https://prove2.me/theorems/11962e6b-b78d-5a50-948a-099e88bb1d12
-- title:
--   Br: binom up
-- statement:
--   The Br construction uses the binom up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L173-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L173-L201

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

theorem PI.EntAtD.W.Br.binom_up {c κ : ZV H N0 N1 →₀ ℕ} {t : H} {a : Fin N0} {b : Fin N1} (hle : up κ t a b ≤ c) :
    (κ (zT t a b) + 1) * (κ (zF t a b) + 1) * binomF c (up κ t a b) =
      binomF c κ * ((c - κ) (zF t a b)) * ((c - κ) (zT t a b)) := by sorry
