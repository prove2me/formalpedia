-- Prove2me | solution 1 for Noba2021.Bridges.stoppedRelativeBarrierHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:32:13.969479+00:00
-- url     : https://prove2.me/submissions/84d32cc7-ffe3-410a-ac13-06d3a80fa513

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Theorems.hex_9b.hex_90.Thm_Noba2021_Bridges_cadlagStoppedObservable
import Theorems.hex_2a.hex_06.Thm_Noba2021_Bridges_stoppingBarrierValueHarmonic
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (a q β δ : ℝ) (ha : 0 < a) (hq : 0 < q) (hδ : 0 < δ) (t : ℝ≥0) :
    let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
    let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
    ∃ Z : Ω → ℝ, Measurable Z ∧
      (∀ᵐ ω ∂P, Z ω=M.X ((σ ω).untopD 0) ω) ∧
      ∀ y∈Icc δ (a-δ),
        Integrable (fun ω => disc q (σ ω)*v M q β a (y+Z ω)) P ∧
        v M q β a y=∫ ω, disc q (σ ω)*v M q β a (y+Z ω) ∂P := by
  dsimp only
  let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
  let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
  obtain ⟨hτ,hB⟩ := Noba2021.Bridges.relativeBandExitClock M δ hδ
  have hσ : IsStoppingTime F σ := hτ.min_const t
  obtain ⟨Z,hZ,hZE⟩ := Noba2021.Bridges.cadlagStoppedObservable M σ hσ 0
  have hSZ (ω : Ω) : σ ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_right _ _)
  have he : ∀ᵐ ω ∂P, Z ω=M.X ((σ ω).untopD 0) ω := by
    filter_upwards [hZE] with ω ho
    cases hs : σ ω with
    | top => exact ((hSZ ω) hs).elim
    | coe r => simpa only [zero_add,hs,WithTop.untopD_coe] using ho r hs
  refine ⟨Z,hZ.mono hσ.measurableSpace_le le_rfl,he,?_⟩
  intro y hy
  apply Noba2021.Bridges.stoppingBarrierValueHarmonic M hM a q y β ha hq σ hσ (fun ω => y+Z ω)
    (measurable_const.add hZ)
  · filter_upwards [hB] with ω ho
    intro u hu
    have H := abs_le.mp (ho.1 u (hu.trans_le (min_le_left _ _)))
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · filter_upwards [hZE] with ω ho
    intro s hs
    rw [ho s hs,zero_add]
