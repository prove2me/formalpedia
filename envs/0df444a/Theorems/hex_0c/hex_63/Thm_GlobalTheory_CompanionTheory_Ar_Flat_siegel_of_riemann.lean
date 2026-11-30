-- Prove2me | Theorems.hex_0c.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Flat_siegel_of_riemann
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.siegel_of_riemann
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:32:33.394801+00:00
-- url     : https://prove2.me/theorems/0c63164a-4364-5318-8e40-be499c203cea
-- title:
--   Flat: siegel of riemann
-- statement:
--   The Flat construction uses the siegel of riemann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelOfRiemann.lean#L27-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelOfRiemann.lean#L27-L181

import Mathlib
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.siegel_of_riemann : ∀ (g : ℕ) (A Bm Hm : Matrix (Fin g) (Fin g) ℂ), Hm.IsHermitian → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm *ᵥ star z).re) → (∀ i j, (A i ⬝ᵥ Hm *ᵥ star (A j)).im = 0 ∧ (Bm i ⬝ᵥ Hm *ᵥ star (Bm j)).im = 0 ∧ (A i ⬝ᵥ Hm *ᵥ star (Bm j)).im = if i = j then -1 else 0) → A.det ≠ 0 ∧ (Bm * A⁻¹)ᵀ = Bm * A⁻¹ ∧ ((Bm * A⁻¹).map im).PosDef ∧ A * Hm * Aᴴ = (((Bm * A⁻¹).map im)⁻¹).map ofReal := by sorry
