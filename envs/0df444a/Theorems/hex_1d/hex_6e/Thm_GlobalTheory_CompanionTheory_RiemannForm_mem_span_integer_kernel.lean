-- Prove2me | Theorems.hex_1d.hex_6e.Thm_GlobalTheory_CompanionTheory_RiemannForm_mem_span_integer_kernel
-- name    : GlobalTheory.CompanionTheory.RiemannForm.mem_span_integer_kernel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:51.620651+00:00
-- url     : https://prove2.me/theorems/1d6e9d11-4c57-4756-8ea0-38bca7107105
-- title:
--   Riemann Form: mem span integer kernel
-- statement:
--   The Riemann Form construction uses the mem span integer kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L33-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RiemannFormHermitianLattice.lean#L33-L91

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

theorem GlobalTheory.CompanionTheory.RiemannForm.mem_span_integer_kernel {g : ℕ} (Bs : Matrix (Fin g) (Fin g) ℤ)
    (hB : (Bs.map (fun x : ℤ => (x : ℝ))).PosSemidef) (n : Fin g → ℝ)
    (hn : Bs.map (fun x : ℤ => (x : ℝ)) *ᵥ n = 0) :
    n ∈ Submodule.span ℝ {p : Fin g → ℝ | ∃ v : Fin g → ℤ, Bs *ᵥ v = 0 ∧ p = fun k => (v k : ℝ)} := by sorry
