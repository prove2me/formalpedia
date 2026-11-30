-- Prove2me | Theorems.hex_42.hex_44.Thm_UpperTheory_V_Ws_Chain_movePs
-- name    : UpperTheory.V.Ws.Chain.movePs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:32:28.356226+00:00
-- url     : https://prove2.me/theorems/42445365-a6f8-56e1-b703-3201d36aa4e1
-- title:
--   Chain: move Ps
-- statement:
--   The Chain construction uses the move Ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/MovePs.lean#L83-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/MovePs.lean#L83-L185

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_1f.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_MovePs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Chain.movePs :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] (Φ : Fr O Γ) {k : Type} [Field k] (a : O →+* k),
      (∀ i g, Φ.χ i g * Φ.χ i.rev g = Φ.ν g) → (∀ v, ∀ s ∈ Φ.Mu v, s ∈ Φ.Gv v) → (∀ v, ∀ s ∈ Φ.Gv v, a (Φ.rt wPs s) = 1) →
      ∀ c : PD Φ.ι Γ k, Φ.IsRes a c → Supp {-wAl} c.r → (∀ v, SuppM {-wAl} (c.n v)) → ∀ y : Φ.ι → k,
      ∃ c' : PD Φ.ι Γ k, Φ.IsRes a c' ∧ c'.r = c.r ∧ ∀ v, SuppM qQ (c'.n v) ∧ c'.n v 1 0 = c.n v 1 0 ∧ c'.n v 2 0 = y v := by sorry
