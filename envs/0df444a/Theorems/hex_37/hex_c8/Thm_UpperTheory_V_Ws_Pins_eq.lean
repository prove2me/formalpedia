-- Prove2me | Theorems.hex_37.hex_c8.Thm_UpperTheory_V_Ws_Pins_eq
-- name    : UpperTheory.V.Ws.Pins.eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:49.947522+00:00
-- url     : https://prove2.me/theorems/37c8c28f-5e2b-527a-8f3c-f84f5225b329
-- title:
--   Pins: eq
-- statement:
--   The Pins construction uses the eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/NnDefs.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/NnDefs.lean#L62-L89

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_e6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Pins.eq {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] {I : Subgroup G} {S : Set G} (h : Pins l I S)
    {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (h0 : (l : R) = 0) (ψ ψ' : G →* Rˣ)
    (hc : AdicCont (maximalIdeal R) fun g => ((ψ g : Rˣ) : R)) (hc' : AdicCont (maximalIdeal R) fun g => ((ψ' g : Rˣ) : R))
    (h1 : ∀ g ∈ I, ((ψ g : Rˣ) : R) - 1 ∈ maximalIdeal R) (h1' : ∀ g ∈ I, ((ψ' g : Rˣ) : R) - 1 ∈ maximalIdeal R)
    (hS : ∀ g ∈ S, ψ g = ψ' g) : ∀ g ∈ I, ψ g = ψ' g := by sorry
