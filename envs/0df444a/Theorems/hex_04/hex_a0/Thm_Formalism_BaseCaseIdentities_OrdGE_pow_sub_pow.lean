-- Prove2me | Theorems.hex_04.hex_a0.Thm_Formalism_BaseCaseIdentities_OrdGE_pow_sub_pow
-- name    : Formalism.BaseCaseIdentities.OrdGE.pow_sub_pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:28:40.240883+00:00
-- url     : https://prove2.me/theorems/04a07643-ffc8-4c09-9c93-50d8862c378a
-- title:
--   Ord GE: pow sub pow
-- statement:
--   The Ord GE construction uses the pow sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/HasUniqueFixedPoint.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/HasUniqueFixedPoint.lean#L71-L78

import Definitions.hex_87.hex_95.Def_Formalism_FrobeniusBaseCase_Statement
import Definitions.hex_ed.hex_99.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_HasUniqueFixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open Formalism Formalism.BaseCaseIdentities
noncomputable section
open Classical
variable {k : Type*} [Field k] {Z : Type*} {C : Type*}

theorem Formalism.BaseCaseIdentities.OrdGE.pow_sub_pow {f g : MvPowerSeries Z k} {n : ℕ} (hf : OrdGE 1 f) (hg : OrdGE 1 g)
    (hfg : OrdGE (n + 1) (f - g)) {N : ℕ} (hN : 1 ≤ N) : OrdGE (n + N) (f ^ N - g ^ N) := by sorry
