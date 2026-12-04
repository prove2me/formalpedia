-- Prove2me | Theorems.hex_18.hex_34.Thm_GlobalTheory_CompanionTheory_KFin_Flag_mem_iff_lift
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.mem_iff_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:43.176401+00:00
-- url     : https://prove2.me/theorems/183438ab-fcc5-578c-b33f-f99a8baceb51
-- title:
--   Flag: mem iff lift
-- statement:
--   The Flag construction uses the mem iff lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L450-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L450-L464

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.Flag.mem_iff_lift (H : IsHerm c h) {a b : V} (hyp : IsHyp h a b) {L L₂ : Submodule 𝔬 V}
    (hE : IsEvenInt c 𝔬 h L) (hE₂ : IsEvenInt c 𝔬 h L₂) (ha : a ∈ L) (hb : b ∈ L)
    (ha₂ : a ∈ L₂) (hb₂ : b ∈ L₂) (q : V ≃ₗ[R] V) (hq : ∀ s t, h (q s) (q t) = h s t)
    (hqa : q a = a) (hqb : q b = b)
    (hp : ∀ m : perp H a b, (m : V) ∈ L ↔ q m ∈ L₂) (z : V) : z ∈ L ↔ q z ∈ L₂ := by sorry
