-- Prove2me | Theorems.hex_17.hex_fa.Thm_DiscreteGroups_sglob_DzFe_sum_pi_psi
-- name    : DiscreteGroups.sglob.DzFe.sum_pi_psi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:27:16.868135+00:00
-- url     : https://prove2.me/theorems/17fabd04-4b20-4ed1-8df9-c5adff8425ad
-- title:
--   Dz Fe: sum pi psi
-- statement:
--   The Dz Fe construction uses the sum pi psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeOrth.lean#L33-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeOrth.lean#L33-L53

import Mathlib
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime]

theorem DiscreteGroups.sglob.DzFe.sum_pi_psi (ψ₀ : AddChar (ZMod g) Circle) (hψ : ψ₀ ≠ 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ZMod g) :
    ∑ f : ι → ZMod g, (ψ₀ (∑ i, f i * c i) : ℂ) = if c = 0 then (g : ℂ) ^ Fintype.card ι else 0 := by sorry
