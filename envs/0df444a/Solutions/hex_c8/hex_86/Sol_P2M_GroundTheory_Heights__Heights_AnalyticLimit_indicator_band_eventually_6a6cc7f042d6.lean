-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_indicator_band_eventually_6a6cc7f042d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:14:22.77902+00:00
-- url     : https://prove2.me/submissions/e36b5357-dd8b-4fd9-ba3b-467b7545e65c

import Mathlib
import Definitions.hex_bb.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncMass
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
import Definitions.hex_5f.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncMass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable integralWith)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {X : Type} (Yo : Set X) (r : X → ℝ) (R₀ : ℝ) (O : ℝ → Set X)
    (hO : ∀ R x, x ∈ O R ↔ x ∈ Yo ∧ r x < R) (x : X) :
    ∀ᶠ n : ℕ in atTop, (O (R₀ + n) \ O R₀).indicator (1 : X → ℝ) x = (tail Yo r R₀).indicator 1 x := by
  by_cases hx : x ∈ Yo
  · obtain ⟨N, hN⟩ := exists_nat_gt (r x - R₀)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have hlt : r x < R₀ + n := by linarith
    by_cases h : R₀ ≤ r x
    · rw [Set.indicator_of_mem, Set.indicator_of_mem]
      · exact show x ∈ Yo ∧ R₀ ≤ r x from ⟨hx, h⟩
      · rw [Set.mem_sdiff, hO, hO]
        exact ⟨⟨hx, hlt⟩, fun h' => absurd h'.2 (not_lt.2 h)⟩
    · rw [Set.indicator_of_notMem, Set.indicator_of_notMem]
      · exact fun h' => h (show x ∈ Yo ∧ R₀ ≤ r x from h').2
      · rw [Set.mem_sdiff, hO, hO]
        exact fun h' => h'.2 ⟨hx, lt_of_not_ge h⟩
  · refine Eventually.of_forall fun n => ?_
    rw [Set.indicator_of_notMem, Set.indicator_of_notMem]
    · exact fun h' => hx (show x ∈ Yo ∧ R₀ ≤ r x from h').1
    · rw [Set.mem_sdiff, hO]
      exact fun h' => hx h'.1.1
end GroundTheory.Heights₂.Heights.AnalyticLimit
