-- Prove2me | solution 1 for SYK.CLT.Setting.higherChaosRemainderLp_le_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:33.77956+00:00
-- url     : https://prove2.me/submissions/6bbc1b1d-1489-4e46-bf4b-43a9cf194610

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Theorems.hex_6e.hex_09.Thm_SYK_CLT_Setting_higherChaosRemainderLp_norm_sq
public import Theorems.hex_fc.hex_d2.Thm_SYK_CLT_Setting_tsum_higherChaosProjection_le_power


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∃ C : ℝ,
      ∀ β : ℝ, |β| < βq → ∀ n : ℕ,
        ‖S.higherChaosRemainderLp β n‖ ^ 2 ≤
          C * (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1)) := by
  obtain ⟨βq, hβq, C, hbound⟩ := S.tsum_higherChaosProjection_le_power
  refine ⟨βq, hβq, C, ?_⟩
  intro β hβ n
  rw [S.higherChaosRemainderLp_norm_sq]
  exact hbound β hβ n
end Setting
end SYK.CLT
