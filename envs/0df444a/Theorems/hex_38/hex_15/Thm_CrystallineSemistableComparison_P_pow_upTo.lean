-- Prove2me | Theorems.hex_38.hex_15.Thm_CrystallineSemistableComparison_P_pow_upTo
-- name    : CrystallineSemistableComparison.P.pow_upTo
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:17.773141+00:00
-- url     : https://prove2.me/theorems/381596f3-2523-5615-b9cd-4ec858020fbc
-- title:
--   P: pow up To
-- statement:
--   The P construction uses the pow up To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L106-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L106-L118

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''

theorem CrystallineSemistableComparison.P.pow_upTo : ∀ {R : Type} [CommRing R] (I : Ideal R), (∀ N : ℕ, I ≤ Ideal.span ((fun a => a ^ N) '' (I : Set R))) → ∀ (N : ℕ) {M : Type w} {M' : Type w'} {M'' : Type w''} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M''] [Module R M] [Module R M'] [Module R M''] (f : M →ₗ[R] M') (g : M' →ₗ[R] M''), ((∀ a ∈ I, InjUpTo (a ^ N) f) → ∀ s ∈ I, InjUpTo s f) ∧ ((∀ a ∈ I, SurjUpTo (a ^ N) f) → ∀ s ∈ I, SurjUpTo s f) ∧ ((∀ a ∈ I, UpTo (a ^ N) f) → Almost I f) ∧ ((∀ a ∈ I, ExactUpTo (a ^ N) f g) → ∀ s ∈ I, ExactUpTo s f g) := by sorry
