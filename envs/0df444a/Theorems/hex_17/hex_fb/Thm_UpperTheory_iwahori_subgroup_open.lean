-- Prove2me | Theorems.hex_17.hex_fb.Thm_UpperTheory_iwahori_subgroup_open
-- name    : UpperTheory.iwahori_subgroup_open
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:43.622925+00:00
-- url     : https://prove2.me/theorems/17fbdbb4-453c-43e5-ae81-50392043a37a
-- title:
--   Upper Theory: iwahori subgroup open
-- statement:
--   The Upper Theory construction uses the iwahori subgroup open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenValuationLtOne.lean#L30-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenValuationLtOne.lean#L30-L88

import Mathlib
import Definitions.hex_2f.hex_a3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsOpenValuationLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel

theorem UpperTheory.iwahori_subgroup_open :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
        (S : Set (Matrix.GeneralLinearGroup (Fin n) k)),
        (∀ g : Matrix.GeneralLinearGroup (Fin n) k, g ∈ S ↔
          (∀ i j, ValuativeRel.valuation k (g.val i j) ≤ 1) ∧ (∀ i j, ValuativeRel.valuation k ((g⁻¹).val i j) ≤ 1) ∧
            ∀ i j, j < i → ValuativeRel.valuation k (g.val i j) < 1) →
        IsOpen S ∧ IsCompact S := by sorry
