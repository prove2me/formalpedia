-- Prove2me | Theorems.hex_38.hex_59.Thm_GlobalTheory_T_holomorphic_lattice_family_local
-- name    : GlobalTheory.T.holomorphic_lattice_family_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:17.043436+00:00
-- url     : https://prove2.me/theorems/3859babf-d8c0-52bf-a473-36bc4436f424
-- title:
--   T: holomorphic lattice family local
-- statement:
--   The T construction uses the holomorphic lattice family local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGermStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGermStatement.lean#L6-L7

import Mathlib
import Definitions.hex_49.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicGroupLawGerm
import Mathlib
import Definitions.hex_2b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicGroupLawGermStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphic_lattice_family_local : ∀ (n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Countable Λ] (B : Set (Fin n → ℂ)), IsOpen B → Convex ℝ B → ∀ (Γ : (Fin n → ℂ) → AddSubgroup (Fin g → ℂ)) (Q : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → ℝ) (e : Λ → Λ → ℝ), (∀ b₀ ∈ B, ∃ N : Set (Fin n → ℂ), IsOpen N ∧ b₀ ∈ N ∧ N ⊆ B ∧ ∃ P : (Fin n → ℂ) → (Λ →+ (Fin g → ℂ)), (∀ x, DifferentiableOn ℂ (fun b => P b x) N) ∧ ∀ b ∈ N, Function.Injective (P b) ∧ (P b).range = Γ b ∧ ∀ x y, Q b (P b x) (P b y) = e x y) → ∃ P : (Fin n → ℂ) → (Λ →+ (Fin g → ℂ)), (∀ x, DifferentiableOn ℂ (fun b => P b x) B) ∧ ∀ b ∈ B, Function.Injective (P b) ∧ (P b).range = Γ b ∧ ∀ x y, Q b (P b x) (P b y) = e x y := by sorry
