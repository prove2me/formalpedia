-- Prove2me | solution 1 for PositivityTheory.CompleteLocalMinorRing.Minor.l_dvd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:36.224472+00:00
-- url     : https://prove2.me/submissions/df888c2e-dd41-4299-9de8-cda12720f8ff

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Theorems.hex_86.hex_51.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_dvd_iff_norm
import Theorems.hex_9f.hex_a2.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_mem_max_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
omit [IsUltrametricDist K]
namespace PositivityTheory.CompleteLocalMinorRing.Minor
theorem _root_.solution [IsLocalRing O] (K : Type) [NormedField K] [Algebra O K] [IsUnitBall O K]
    [NormedAlgebra ℚ_[l] K] : ∀ c ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, (l : O) ∣ c ^ n := by
  intro c hc
  rw [mem_max_iff (K := K)] at hc
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (l_ne_zero (K := K) l)) hc
  refine ⟨n, (dvd_iff_norm (K := K) (by rw [map_natCast]; exact l_ne_zero l)).2 ?_⟩
  rw [map_pow, norm_pow, map_natCast]
  exact hn.le
end PositivityTheory.CompleteLocalMinorRing.Minor
