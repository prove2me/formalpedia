-- Prove2me | solution 1 for RefractedLevy2010.Bridges.spectrallyNegativeNaturalDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:29.368424+00:00
-- url     : https://prove2.me/submissions/2c895b91-0e42-48d1-b352-1f52a2f0f160

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_1c.hex_ca.Thm_RefractedLevy2010_Bridges_levyNaturalFiltrationIndep

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hm : ∀ t,Measurable (X t))
    (hNeg : ∀ᵐ ω ∂P,∀ t l,0 < t →
      Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 l) → X t ω≤l)
    (c σ : ℝ) (ν : Measure ℝ) (hσ : 0≤σ) (hν : ν (Ici 0)=0)
    (hνi : (∫⁻ z,ENNReal.ofReal (min 1 (z^2)) ∂ν)<⊤)
    (hL : ∀ t θ,0≤θ → Integrable (fun ω => Real.exp (θ*X t ω)) P ∧
      (∫ ω,Real.exp (θ*X t ω) ∂P)=Real.exp ((t:ℝ)*laplaceExponent c σ ν θ)) :
    ∃ (𝓕 : Filtration ℝ≥0 mΩ) (Y : SpectrallyNegativeLevy P 𝓕),
      Y.c=c ∧ Y.σ=σ ∧ Y.ν=ν ∧ ∀ᵐ ω ∂P, ∀ t,Y.X t ω=X t ω := by
  classical
  let good (ω : Ω) := IsCadlag (fun t => X t ω) ∧ ∀ t l,0 < t →
    Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 l) → X t ω≤l
  have hGood : ∀ᵐ ω ∂P, good ω := hX.cadlag_ae.and hNeg
  obtain ⟨bad,hbad,hbM,hb0⟩ := exists_measurable_superset_of_null (ae_iff.mp hGood)
  let Z (t : ℝ≥0) (ω : Ω) := if ω ∈ bad then 0 else X t ω
  have hSame : ∀ᵐ ω ∂P,∀ t,Z t ω=X t ω := by
    have hBad : ∀ᵐ ω ∂P,ω ∉ bad := ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using hb0)
    filter_upwards [hBad] with ω hω t
    exact if_neg hω
  have hEq (t : ℝ≥0) : Z t=ᵐ[P] X t := hSame.mono fun ω h => h t
  have hZm (t : ℝ≥0) : Measurable (Z t) := measurable_const.ite hbM (hm t)
  have hz₀ : Z 0 = fun _ => 0 := by funext ω; simp [Z,hX.start_zero]
  have HCad (ω : Ω) : IsCadlag (fun t => Z t ω) := by
    by_cases hω : ω∈bad
    · intro t
      simp only [Z,if_pos hω]
      exact ⟨continuousWithinAt_const,⟨0,tendsto_const_nhds⟩⟩
    · have H : good ω := not_not.mp (fun hn => hω (hbad hn))
      simpa only [Z,if_neg hω] using H.1
  have HNeg (ω : Ω) (t : ℝ≥0) (l : ℝ) (ht : 0<t)
      (h : Tendsto (fun s => Z s ω) (𝓝[<] t) (𝓝 l)) : Z t ω≤l := by
    by_cases hω : ω∈bad
    · haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      have he : l=0 := tendsto_nhds_unique (by simpa only [Z,if_pos hω] using h)
        (tendsto_const_nhds (x := (0:ℝ)))
      simp [Z,hω,he]
    · have H : good ω := not_not.mp (fun hn => hω (hbad hn))
      simpa only [Z,if_neg hω] using H.2 t l ht (by simpa only [Z,if_neg hω] using h)
  have hZD (s t : ℝ≥0) : increment Z s t =ᵐ[P] increment X s t := (hEq t).sub (hEq s)
  have hZ : IsLevyProcess Z P := by
    refine ⟨hz₀,?_,?_,.of_forall HCad⟩
    · intro n t ht
      exact (hX.indep_increments n t ht).congr (fun i => (hZD _ _).symm)
    · intro s t
      refine ⟨((hZm _).sub (hZm _)).aemeasurable,((hZm _).sub (hZm _)).aemeasurable,?_⟩
      rw [Measure.map_congr (hZD s (s+t)),Measure.map_congr (hZD 0 t)]
      exact (hX.stationary_increments s t).map_eq
  let 𝓕 := Filtration.natural Z (fun t => (hZm t).stronglyMeasurable)
  let Y : SpectrallyNegativeLevy P 𝓕 := {
    X := Z
    c := c
    σ := σ
    ν := ν
    isProbability := ‹IsProbabilityMeasure P›
    σ_nonneg := hσ
    ν_Ici := hν
    ν_integrable := hνi
    X_zero := congrFun hz₀
    rightCont := fun ω t => (HCad ω t).1
    leftLim := fun ω t _ => (HCad ω t).2
    noPosJumps := HNeg
    adapted := fun t => measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun u (_ : u ≤ t) => MeasurableSpace.comap (Z u) inferInstance) t le_rfl)
    indepIncrements := fun s t hst => Bridges.levyNaturalFiltrationIndep P Z hZ hZm s t hst
    stationaryIncrements := by
      intro s t hst
      have H := hZ.stationary_increments s (t-s)
      have hr : s+(t-s)=t := add_tsub_cancel_of_le hst
      rw [hr] at H
      have h' : increment Z 0 (t-s)=Z (t-s) := by funext ω; simp [increment,hz₀]
      rwa [h'] at H
    laplace := by
      intro t θ hθ
      have hE : (fun ω => Real.exp (θ*Z t ω)) =ᵐ[P] (fun ω => Real.exp (θ*X t ω)) :=
        (hEq t).mono fun ω h => congrArg (fun w => Real.exp (θ*w)) h
      exact ⟨(hL t θ hθ).1.congr hE.symm,(integral_congr_ae hE).trans (hL t θ hθ).2⟩ }
  exact ⟨𝓕,Y,rfl,rfl,rfl,hSame⟩
