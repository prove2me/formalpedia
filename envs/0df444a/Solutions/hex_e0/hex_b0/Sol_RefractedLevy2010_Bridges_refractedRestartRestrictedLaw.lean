-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedRestartRestrictedLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:00:33.932249+00:00
-- url     : https://prove2.me/submissions/b92c5c87-0e15-4e01-b2a1-12c5dff02a8d

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_91.hex_89.Thm_RefractedLevy2010_Bridges_refractedRestartPath
import Theorems.hex_73.hex_a8.Thm_RefractedLevy2010_Bridges_monotoneIntegralFeedbackStability

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (Q : Measure Ω) (hQ : Q ≪ P)
    (τ : Ω → ℝ≥0) (J : Ω → Θ) (hJ : Measurable J)
    (Z : ℝ≥0 → Θ → ℝ) (hZ : ∀ ω t, Z t (J ω) = X.X (τ ω+t) ω-X.X (τ ω) ω)
    (V : ℝ → ℝ≥0 → Θ → ℝ) (hV : Measurable (fun p : ℝ × ℝ≥0 × Θ => V p.1 p.2.1 p.2.2))
    (hEq : ∀ᵐ η ∂(Q.map J), ∀ (y : ℝ) (t : ℝ≥0),
      V y t η = y+Z t η -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal η then (1 : ℝ) else 0)) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, U (τ ω+t) ω = V (U (τ ω) ω) t (J ω) := by
  have hE : ∀ᵐ ω ∂Q, ∀ (y : ℝ) (t : ℝ≥0),
      V y t (J ω) = y+Z t (J ω) -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal (J ω) then (1 : ℝ) else 0) :=
    ae_of_ae_map hJ.aemeasurable hEq
  filter_upwards [hQ.ae_le (RefractedLevy2010.Bridges.refractedRestartPath X δ b x U hU),hE] with ω hR hE
  intro t
  let y := U (τ ω) ω
  let F (s : ℝ) := y+X.X (τ ω+s.toNNReal) ω-X.X (τ ω) ω
  let u (s : ℝ) := U (τ ω+s.toNNReal) ω
  let v (s : ℝ) := V y s.toNNReal (J ω)
  let r (s : ℝ) : ℝ := if b < s then 1 else 0
  have hmon : Monotone r := by
    intro s z h
    by_cases hs : b < s
    · simp [r,hs,hs.trans_le h]
    · simp [r,hs]; split_ifs <;> norm_num
  have hr : Measurable r :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  have hu : Measurable u :=
    hU.2.1.1.comp ((measurable_const.add measurable_real_toNNReal).prodMk measurable_const)
  have hv : Measurable v :=
    hV.comp (measurable_const.prodMk (measurable_real_toNNReal.prodMk measurable_const))
  have hI (w : ℝ → ℝ) (hw : Measurable w) (l z : ℝ) : IntervalIntegrable (fun s => r (w s)) volume l z :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (hr.comp hw).aestronglyMeasurable
      (Eventually.of_forall fun s => by dsimp [r]; split_ifs <;> norm_num)
  have hUeq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t : ℝ)) :
      u s = F s - δ*∫ z in (0 : ℝ)..s, r (u z) := by
    simpa only [u,F,y,r,Real.coe_toNNReal _ hs.1,add_sub_assoc] using hR (τ ω) s.toNNReal
  have hVeq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t : ℝ)) :
      v s = F s - δ*∫ z in (0 : ℝ)..s, r (v z) := by
    simpa only [v,F,r,hZ,Real.coe_toNNReal _ hs.1,add_sub_assoc] using hE y s.toNNReal
  have H := RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability
    F F u v r hmon δ (t : ℝ) 0 hδ t.coe_nonneg le_rfl
    (hI u hu) (hI v hv) hUeq hVeq (fun s _ => by simp) (t : ℝ) ⟨t.coe_nonneg,le_rfl⟩
  have h : u (t : ℝ) = v (t : ℝ) := by
    have hh : |u (t : ℝ)-v (t : ℝ)| ≤ 0 := by simpa using H
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  simpa only [u,v,y,Real.toNNReal_coe] using h
