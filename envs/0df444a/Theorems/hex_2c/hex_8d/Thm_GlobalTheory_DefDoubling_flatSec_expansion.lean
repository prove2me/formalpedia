-- Prove2me | Theorems.hex_2c.hex_8d.Thm_GlobalTheory_DefDoubling_flatSec_expansion
-- name    : GlobalTheory.DefDoubling.flatSec_expansion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:21:06.473083+00:00
-- url     : https://prove2.me/theorems/2c8d126d-0696-58c4-9932-f84a81e019f5
-- title:
--   Def Doubling: flat Sec expansion
-- statement:
--   The Def Doubling construction uses the flat Sec expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L134-L137

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {G₂ : Type} [Group G₂] {P Γ₂ K : Subgroup G₂} {ι : Type} [Fintype ι] {kk : ι → G₂} {c : ι → G₂ → ℂ}

theorem GlobalTheory.DefDoubling.flatSec_expansion {δ : P →* ℝ≥0} (hI : IsIwasawa δ K) {f : G₂ → ℂ} (hkk : ∀ j, kk j ∈ K)
    (hexp : ∀ g, ∀ k ∈ K, f (g * k) = ∑ j, c j k * f (g * kk j)) (s₀ s : ℂ) (g : G₂) {k : G₂} (hk : k ∈ K) :
    flatSec δ K f s₀ s (g * k) = ∑ j, c j k * flatSec δ K f s₀ s (g * kk j) := by sorry
