-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.firstPassageRootLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:02.955118+00:00
-- url     : https://prove2.me/submissions/af39ab90-e4d2-4a8b-8838-6b4fe283c3af

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L) :
    (∀ r : ℝ, 0 ≤ r → IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = r} (phi L r)) ∧
    Tendsto (phi L) (𝓝[>] (0 : ℝ)) (𝓝 (phi L 0)) := by
  have hn : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have h0 : L.ψ 0 = 0 := by
    simp [SpectrallyNegativeLevy.ψ, laplaceExponent]
  have hlarge (k : ℝ) : ∃ t : ℝ, 0 < t ∧ k < L.ψ t := by
    let k' := max k 1 + 1
    have hk' : 0 < k' := by dsimp [k']; linarith [le_max_right k (1 : ℝ)]
    obtain ⟨hθ', hrt', _⟩ :=
      Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn k' hk'
    refine ⟨_, hθ', ?_⟩
    rw [hrt'.1.2]
    dsimp [k']
    linarith [le_max_left k (1 : ℝ)]
  have hdom (r : ℝ) (hr : 0 ≤ r) :=
    Kyprianou.Ch08.StageB.source_result81_convex_root_bridge
      L.ψ h0 (levy_laplace_exponent_convexOn_nonnegative L)
      ((levy_laplace_exponent_continuousOn_nonnegative L).mono Ioi_subset_Ici_self) hlarge r hr
  refine ⟨fun r hr => (hdom r hr).1.2, ?_⟩
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have hφ := (hdom r hr.le).1.2.1
    have he : L.ψ (phi L r) = r := hφ.2
    exact hl.trans (((hdom 0 le_rfl).2 (phi L r) hφ.1).2 (by rw [he]; exact hr))
  · intro l hl
    have hln : 0 ≤ l := (hdom 0 le_rfl).1.2.1.1.trans hl.le
    have hψ := ((hdom 0 le_rfl).2 l hln).1 hl
    have he : ∀ᶠ r : ℝ in 𝓝[>] 0, r < L.ψ l :=
      (eventually_lt_nhds hψ).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, he] with r hr hh
    change 0 < r at hr
    exact ((hdom r hr.le).2 l hln).2 hh
