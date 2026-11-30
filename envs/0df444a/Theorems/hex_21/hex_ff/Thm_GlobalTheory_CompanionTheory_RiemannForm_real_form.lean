-- Prove2me | Theorems.hex_21.hex_ff.Thm_GlobalTheory_CompanionTheory_RiemannForm_real_form
-- name    : GlobalTheory.CompanionTheory.RiemannForm.real_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:55.186544+00:00
-- url     : https://prove2.me/theorems/21ff16b7-10b8-4a56-8cd5-5cd25e687e0c
-- title:
--   Riemann Form: real form
-- statement:
--   The Riemann Form construction uses the real form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L93-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L93-L123

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_57.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RiemannForm

theorem GlobalTheory.CompanionTheory.RiemannForm.real_form {g : ℕ} (Br S Y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c) (hS : Sᵀ = S)
    (hBr : Brᵀ = Br)
    (hpos : ∀ v, Br *ᵥ v = 0 → c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Y *ᵥ v)
    (hSY : ∀ n, Br *ᵥ n = 0 → S *ᵥ (Y *ᵥ n) = n)
    (hBS : ∀ y, Br *ᵥ (S *ᵥ y) = 0) (y : Fin g → ℝ) :
    0 ≤ y ⬝ᵥ S *ᵥ y ∧ c * (y ⬝ᵥ S *ᵥ y) ≤ y ⬝ᵥ y ∧
      (y ⬝ᵥ S *ᵥ y = 0 → ∃ w, Br *ᵥ w = y) := by sorry
