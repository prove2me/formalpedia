-- Prove2me | solution 1 for GlobalTheory.T.rankinIntegral_tendsto_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:03:40.451496+00:00
-- url     : https://prove2.me/submissions/872a7d6a-c8e8-481c-9fea-8e1616c726fa

import Mathlib
import Definitions.hex_9c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinIntegralTendstoAtZero
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_62.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinIntegralTendstoAtZeroStatement
import Theorems.hex_bf.hex_d6.Thm_GlobalTheory_EisM_rankin_tendsto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k j L L' N : ℕ) (ε : DirichletCharacter ℂ N) (Φ : ℤ × ℤ → ℂ) (ρ : ℍ → ℝ) (h b : ℕ → ℂ), 1 ≤ k → 2 ≤ j → 0 < L → 0 < L' → N ∣ L' → Wt L' ρ → CF k L' (ch ε) h → PolyB b → (∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C) → Tendsto (fun s : ℝ => pet k ρ (qs h) (fun τ => qs b τ * lat j s L (0, 1) Φ τ * ((τ.im ^ s : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (pet k ρ (qs h) (fun τ => qs b τ * lat j 0 L (0, 1) Φ τ))) := by
  first | exact @GlobalTheory.EisM.rankin_tendsto | exact GlobalTheory.EisM.rankin_tendsto | (intros; apply GlobalTheory.EisM.rankin_tendsto <;> assumption)
end _root_.GlobalTheory.T
