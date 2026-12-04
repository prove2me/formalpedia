-- Prove2me | solution 1 for GlobalTheory.T.exists_wittVector_trace_one_finiteLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:53:56.372456+00:00
-- url     : https://prove2.me/submissions/8a2d3f7b-a878-44a2-89bc-5c60647f2e95

import Mathlib
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorTraceOneFiniteLevel
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_52.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorTraceOneFiniteLevelStatement
import Theorems.hex_a7.hex_70.Thm_GlobalTheory_UnramifiedCrys_exists_witt_trace_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (R : Type) [CommRing R] [IsDomain R] [CharP R p] [PerfectRing R p] (ρ : G →* (R ≃+* R)) (m : ℕ), 0 < m → Finite (G ⧸ GlobalTheory.UnramifiedCrys.fixer ρ p m) → ∃ τ : WittVector p R, (∀ g ∈ GlobalTheory.UnramifiedCrys.fixer ρ p m, WittVector.map (ρ g).toRingHom τ = τ) ∧ ∑ᶠ x : G ⧸ GlobalTheory.UnramifiedCrys.fixer ρ p m, WittVector.map (ρ x.out).toRingHom τ = 1 := by
  first | exact @GlobalTheory.UnramifiedCrys.exists_witt_trace_one | exact GlobalTheory.UnramifiedCrys.exists_witt_trace_one | (intros; apply GlobalTheory.UnramifiedCrys.exists_witt_trace_one <;> assumption)
end _root_.GlobalTheory.T
