-- Prove2me | Theorems.hex_25.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_DetMod_main
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:39:50.664809+00:00
-- url     : https://prove2.me/theorems/25532003-a51c-5dc7-b0ee-f84d3fa09313
-- title:
--   Det Mod: main
-- statement:
--   The Det Mod construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MultilinearSubMem.lean#L76-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MultilinearSubMem.lean#L76-L141

import Mathlib
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.DetMod

theorem GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.main : ∀ (O K : Type) [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K] (N : ℕ) (Λ : Submodule O (Fin N → K)) (𝔞 : Ideal O) (γ : Matrix (Fin N) (Fin N) K), Λ.FG → Submodule.span K (Λ : Set (Fin N → K)) = ⊤ → (∀ x ∈ Λ, γ *ᵥ x - x ∈ 𝔞 • Λ) → ∃ a ∈ 𝔞, γ.det = 1 + algebraMap O K a := by sorry
