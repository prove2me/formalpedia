-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.g_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:08.938108+00:00
-- url     : https://prove2.me/submissions/32ab5bb7-7d4e-44aa-b0d4-adb504cf99d5

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Theorems.hex_3c.hex_c4.Thm_PositivityTheory_UnitarySelfGeneration_GMon_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (e : ℕ) (S : Finset (Fin e)) (F : (Fin e → ℂ) → ℂ) (r : ℝ), 0 < r → AnalyticOnNhd ℂ F (Metric.ball 0 r) → (∀ z ∈ Metric.ball (0 : Fin e → ℂ) r, (∀ i ∈ S, z i ≠ 0) → F z ≠ 0) → ∃ (m : Fin e → ℕ) (u : (Fin e → ℂ) → ℂ), (∀ i, i ∉ S → m i = 0) ∧ AnalyticOnNhd ℂ u (Metric.ball 0 r) ∧ (∀ z ∈ Metric.ball (0 : Fin e → ℂ) r, u z ≠ 0) ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) r, F z = u z * ∏ i, z i ^ m i := by
  intro e S F r hr
  induction S using Finset.induction_on generalizing F with
  | empty =>
    intro hF hne
    exact ⟨fun _ => 0, F, fun _ _ => rfl, hF, fun z hz => hne z hz (by simp), fun z _ => by simp⟩
  | insert i S hi ih =>
    intro hF hne
    obtain ⟨k, G, hG, hGne, hFG⟩ := GMon.step hr S i hF fun z hz hzi hzS => hne z hz fun j hj => by
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj]; exact hzi
      · exact hzS j hj fun h => hi (h ▸ hj)
    obtain ⟨m, u, hm, hu, hu0, hE⟩ := ih G hG fun z hz hzS => hGne z hz fun j hj _ => hzS j hj
    refine ⟨m + Pi.single i k, u, fun j hj => ?_, hu, hu0, fun z hz => ?_⟩
    · rw [Finset.mem_insert, not_or] at hj
      simp [hm j hj.2, Pi.single_eq_of_ne hj.1]
    · rw [hFG z hz, hE z hz]
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      have : ∏ j, z j ^ (Pi.single i k : Fin e → ℕ) j = z i ^ k := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      rw [this]
      ring
end PositivityTheory.UnitarySelfGeneration
