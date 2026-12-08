-- Prove2me | solution 1 for LoeffenRenaud2010.theorem12
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:03:51.983513+00:00
-- url     : https://prove2.me/submissions/97f6e340-5298-4f2b-ae7e-768533cdbca1

import Theorems.hex_c8.hex_9f.Thm_LoeffenRenaud2010_Bridges_actual_finite_tail_exponent_approximation
import Theorems.hex_f2.hex_07.Thm_LoeffenRenaud2010_Bridges_actual_finite_tail_approximation_shape
import Theorems.hex_4d.hex_25.Thm_LoeffenRenaud2010_Bridges_scale_regularity_from_finite_tail_approximations
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧
      LoeffenRenaud2010.LogConvex (deriv W) := by
  let r := fun n : ℕ => (n : ℝ)+1
  let δ := fun n => (r n)⁻¹
  let z := fun n (y : ℝ) => min (y+δ n) 0
  let η := fun n => (X.ν.restrict (Iio (-(δ n)))).map (fun y => y+δ n)
  let w := fun n => X.σ^2*(r n)^2/2
  let T := fun n (x : ℝ) => LoeffenRenaud2010.jumpTail (η n) x + w n*Real.exp (-(r n)*x)
  let c := (Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ))
  let d := fun n => X.c-(∫ y in Iio (0 : ℝ), z n y*c y ∂X.ν)+w n/r n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hδ (n : ℕ) : 0 < δ n := inv_pos.mpr (hr n)
  have hN : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ θ ≥ β₀, q + 1 < X.ψ θ := by
    have hq1 : 0 < q+1 := by linarith
    by_cases hBV : X.BoundedVariation
    · have hD : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hBV,Or.inl h⟩)
      exact AvramDividend.Classical.p2m81_bv_driftpos_eventual_psi_above_no_standing_public X (q+1) hq1 hD hBV
    · exact AvramDividend.Classical.chat04_psi_eventually_gt_of_unbounded_variation X (q+1) hq1 hBV
  obtain ⟨β₀,hβ₀,hβ⟩ := hN
  let s := max 1 β₀
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
  have hLap (θ : ℝ) (hθ : s ≤ θ) : q < X.ψ θ ∧
      IntegrableOn (fun y => Real.exp (-θ*y)*W y) (Ioi 0) ∧
        (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = (X.ψ θ-q)⁻¹ := by
    have hqθ := (lt_add_one q).trans (hβ θ ((le_max_right _ _).trans hθ))
    exact ⟨hqθ,by simpa only [neg_mul] using hW.2.2.2.2 θ (hs.le.trans hθ) hqθ⟩
  exact LoeffenRenaud2010.Bridges.scale_regularity_from_finite_tail_approximations T d X.ψ W q s
    hq hs (hW.2.2.1.mono Ioi_subset_Ici_self) (fun x hx => hW.2.1 x hx.le)
    (fun n => LoeffenRenaud2010.Bridges.actual_finite_tail_approximation_shape X.ν (δ n) (r n)
      X.σ (hδ n) (hr n) X.ν_integrable hlc) hLap
    (LoeffenRenaud2010.Bridges.actual_finite_tail_exponent_approximation X)
