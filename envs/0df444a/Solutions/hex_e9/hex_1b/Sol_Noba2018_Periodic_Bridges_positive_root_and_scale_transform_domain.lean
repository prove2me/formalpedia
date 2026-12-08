-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:06:19.830959+00:00
-- url     : https://prove2.me/submissions/71f319cd-cfb4-45d0-b12a-cc6b886deda9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) :
    0 < phi L q ∧ IsGreatest {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = q} (phi L q) ∧
        ∀ θ : ℝ, 0 ≤ θ → (phi L q < θ ↔ q < L.ψ θ) := by
  have H (r : ℝ) (hr : 0 < r) : ∃ t : ℝ, 0 ≤ t ∧ ∀ θ : ℝ, t ≤ θ → r < L.ψ θ := by
    by_cases h : L.BoundedVariation
    · have hd : 0 < L.drift := lt_of_not_ge (fun hl => hL.1 ⟨h,Or.inl hl⟩)
      exact p2m81_bv_driftpos_eventual_psi_above_no_standing_public L r hr hd h
    · exact chat04_psi_eventually_gt_of_unbounded_variation L r hr h
  have hlarge (r : ℝ) : ∃ t : ℝ, 0 < t ∧ r < L.ψ t := by
    obtain ⟨t,ht,hT⟩ := H (max r 1) (lt_of_lt_of_le zero_lt_one (le_max_right r 1))
    have ht' : t ≤ t+1 := by linarith
    exact ⟨t+1,by linarith,(le_max_left r 1).trans_lt (hT (t+1) ht')⟩
  have hzero : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hDom := Kyprianou.Ch08.StageB.source_result81_convex_root_bridge L.ψ hzero
      (levy_laplace_exponent_convexOn_nonnegative L)
      ((levy_laplace_exponent_continuousOn_nonnegative L).mono Ioi_subset_Ici_self)
      hlarge q hq.le
  have hgreatest : IsGreatest {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = q} (phi L q) :=
    ⟨hDom.1.2.1,hDom.1.2.2⟩
  refine ⟨lt_of_le_of_ne hgreatest.1.1 ?_,hgreatest,hDom.2⟩
  intro h
  have he : L.ψ (phi L q) = q := hgreatest.1.2
  rw [← h,hzero] at he
  exact hq.ne' he.symm
