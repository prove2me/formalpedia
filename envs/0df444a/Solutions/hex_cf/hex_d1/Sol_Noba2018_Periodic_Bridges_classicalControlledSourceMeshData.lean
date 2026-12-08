-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalControlledSourceMeshData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:49.606492+00:00
-- url     : https://prove2.me/submissions/fc45b6f6-614e-450c-bef3-57adcad31a7e

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_74.hex_9c.Thm_Noba2018_Periodic_Bridges_classicalRightLimitTendstoPrepayment
open MeasureTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

/-- Actual source states used on active left grid nodes are adapted and
stay in the shifted generator band. The left-limit source state remains
in the same band through the closed terminal time, even at true ruin. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R : ℝ) (hD : IsAdmissible X x D) [𝓕.IsRightContinuous]
    (θ : Ω → ℝ≥0)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + δ + X.X t ω ≤ R) :
    let U := fun t ω => x + δ + X.X t ω - rightLimit D t ω
    let V := fun t ω => x + δ + Function.leftLim (fun s => X.X s ω) t - D t ω
    Adapted 𝓕 U ∧
      (∀ ω s, s < θ ω → U s ω ∈ Icc δ R) ∧
      (∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω))) ∧
      (∀ ω t, 0 < t → t ≤ θ ω → V t ω ∈ Icc δ R) := by
  let U := fun t ω => x + δ + X.X t ω - rightLimit D t ω
  let V := fun t ω => x + δ + Function.leftLim (fun s => X.X s ω) t - D t ω
  have hU : Adapted 𝓕 U := by
    have hAd := dividendStrategy_rightLimit_adapted_rightCont D hD.1
    rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at hAd
    exact fun t => (measurable_const.add (X.adapted t)).sub (hAd t)
  have hUband (ω : Ω) (s : ℝ≥0) (hs : s < θ ω) : U s ω ∈ Icc δ R := by
    have hfund := hD.2 ω s (Or.inr ((ENNReal.coe_lt_coe.mpr hs).trans_le (hθ ω)))
    change rightLimit D s ω - D s ω ≤ x + X.X s ω - D s ω at hfund
    have hs0 : 0 ≤ rightLimit D s ω := by
      calc
        0 = D 0 ω := (hD.1.1 ω).symm
        _ ≤ D s ω := hD.1.2.1 ω (by positivity)
        _ ≤ rightLimit D s ω := at_le_rightLimit D hD.1 ω s
    have hUp := hR ω s hs.le
    change δ ≤ U s ω ∧ U s ω ≤ R
    dsimp only [U]
    constructor <;> linarith
  have hV (ω : Ω) (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω)) := by
    exact (tendsto_const_nhds.add (tendsto_leftLim_of_tendsto (X.leftLim ω t ht))).sub
      (classicalRightLimitTendstoPrepayment D hD.1 ω t)
  refine ⟨hU,hUband,hV,?_⟩
  intro ω t ht htw
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  apply isClosed_Icc.mem_of_tendsto (hV ω t ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hUband ω s ((show s < t from hs).trans_le htw)
