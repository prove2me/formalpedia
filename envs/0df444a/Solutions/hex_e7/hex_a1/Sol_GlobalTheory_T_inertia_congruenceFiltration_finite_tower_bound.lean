-- Prove2me | solution 1 for GlobalTheory.T.inertia_congruenceFiltration_finite_tower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:05.032939+00:00
-- url     : https://prove2.me/submissions/f2c302bd-e071-4e6d-8b8f-19b85e604614

import Mathlib
import Definitions.hex_0f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCongruenceFiltrationFiniteTowerBound
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCongruenceFiltrationFiniteTowerBoundStatement
import Theorems.hex_82.hex_c6.Thm_GlobalTheory_PMon_Ram_finiteTowerBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E T : ℕ) (G : ℕ → Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → OrdIs L p E → AxIn K L p → Antitone G → G 0 ≤ lowerRamificationGroup K L 0 → ¬ G 0 ≤ G 1 → (∀ σ ∈ G 0, σ ^ p ∈ G 1) → (∀ j, j + 1 ≤ 2 * T + 8 → ∀ σ ∈ G 0, σ ^ p ∈ G (j + 1) → σ ∈ G j) → (∀ k ≤ 2 * T, Detects p 8 (G k) (G (k + 8))) → 2 ^ T * Nat.card ↥(G 0) < E := by
  first | exact @GlobalTheory.PMon.Ram.finiteTowerBound | exact GlobalTheory.PMon.Ram.finiteTowerBound | (intros; apply GlobalTheory.PMon.Ram.finiteTowerBound <;> assumption)
end _root_.GlobalTheory.T
