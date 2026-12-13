-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianNegativeCompoundCompactCoupling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:36:31.539265+00:00
-- url     : https://prove2.me/submissions/7117710f-8f06-4698-9217-931eb23032c5

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_b2.hex_55.Thm_ProbabilityTheory_isBrownianReal_brownian
import Theorems.hex_5a.hex_7c.Thm_RefractedLevy2010_Bridges_unitPoissonFromPointFamily
import Theorems.hex_b8.hex_f9.Thm_RefractedLevy2010_Bridges_poissonDiffusionStrongCoupling
import Theorems.hex_b1.hex_a9.Thm_RefractedLevy2010_Bridges_coupledNegativePoissonDriver
import Theorems.hex_1c.hex_d0.Thm_RefractedLevy2010_Bridges_measurableCompactUniformVersion

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (σ : ℝ) (hσ : 0≤σ) :
    ∃ (v : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ StrictMono v ∧ (∀ n,σ<(v n:ℝ)) ∧
      ∃ (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ),
        (∀ n,IsLevyProcess (F n) P) ∧ (∀ n t,Measurable (F n t)) ∧
        (∀ t,Measurable (G t)) ∧ G 0=(fun _ => 0) ∧
        (∀ᵐ ω ∂P,∀ n,Antitone (fun t => F n t ω-σ*(v n:ℝ)*(t:ℝ))) ∧
        (∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t=>F n t ω) (fun t=>G t ω) atTop (Iic T)) ∧
        ∀ n t θ, Integrable (fun ω => Real.exp (θ*F n t ω)) P ∧
          (∫ ω,Real.exp (θ*F n t ω) ∂P)
          = Real.exp ((t:ℝ)*((v n:ℝ)^2*(Real.exp (-(σ/(v n:ℝ))*θ)-1+(σ/(v n:ℝ))*θ))) := by
  classical
  obtain ⟨Ω,mΩ,P,N,hP,hN⟩ := Bridges.unitPoissonFromPointFamily
  letI := mΩ
  letI := hP
  obtain ⟨ι,hι,Ω',mΩ',Q,hQ,Y,B,hB,hY,hCad,hU⟩ :=
    Bridges.poissonDiffusionStrongCoupling P gaussianLimit N hN brownian isBrownianReal_brownian
  letI := mΩ'
  letI := hQ
  have hvT : Tendsto (fun n => (ι n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hι.tendsto_atTop
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((tendsto_atTop.mp hvT) (σ+1))
  let κ (n : ℕ) := j+n
  have hκ : StrictMono κ := fun _ _ h => Nat.add_lt_add_left h _
  let v := ι ∘ κ
  have hv (n : ℕ) : σ < (v n:ℝ) := by
    have hh := hj (κ n) (Nat.le_add_right _ _)
    change σ < (ι (κ n):ℝ); linarith
  have hV (n : ℕ) : 0 < (v n:ℝ) := hσ.trans_lt (hv n)
  have hC (n : ℕ) : ∀ᵐ ω ∂Q,IsCadlag (fun t => Y (κ n) t ω) := by
    refine Eventually.of_forall fun ω t => ?_
    have H := hCad (κ n) ω
    refine ⟨?_,?_⟩
    · have h₁ := (H.1 (t:ℝ) t.2).comp (continuous_subtype_val.continuousWithinAt (s := Ici t))
        (fun s hs => mem_Ici.mpr (NNReal.coe_le_coe.mpr (mem_Ici.mp hs)))
      simpa only [Function.comp_def,Real.toNNReal_coe] using h₁
    · by_cases ht : 0<t
      · obtain ⟨l,hl⟩ := H.2 (t:ℝ) (NNReal.coe_pos.mpr ht)
        have hh : Tendsto (fun s : ℝ≥0 => (s:ℝ)) (𝓝[<] t) (𝓝[<] (t:ℝ)) :=
          (continuous_subtype_val.continuousWithinAt (s := Iio t)).tendsto_nhdsWithin
          (fun s hs => mem_Iio.mpr (NNReal.coe_lt_coe.mpr (mem_Iio.mp hs)))
        exact ⟨l,by simpa only [Function.comp_def,Real.toNNReal_coe] using hl.comp hh⟩
      · have h : t=0 := le_antisymm (le_of_not_gt ht) bot_le
        subst t
        exact ⟨0,by simp⟩
  choose F hF hFm hE hA hM using fun n =>
    Bridges.coupledNegativePoissonDriver P Q N hN (Y (κ n)) (v n:ℝ) σ (hV n) hσ (hC n) (hY (κ n)).symm
  have hSame : ∀ᵐ ω ∂Q,∀ n t,F n t ω= -σ*Y (κ n) t ω := ae_all_iff.mpr hE
  have hUX : ∀ᵐ ω ∂Q,∃ H : ℝ≥0 → ℝ,
      (∀ t,Tendsto (fun n=>F n t ω) atTop (𝓝 (H t))) ∧
      ∀ T,TendstoUniformlyOn (fun n t=>F n t ω) H atTop (Iic T) := by
    filter_upwards [hSame,hU] with ω hω hu
    let H (t : ℝ≥0) := -σ*B t ω
    have Huni (T : ℝ≥0) : TendstoUniformlyOn (fun n t=>F n t ω) H atTop (Iic T) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro e he
      filter_upwards [hκ.tendsto_atTop.eventually (hu T (e/(σ+1)) (by positivity))] with n hn t ht
      simp only [Real.dist_eq,hω,H]
      rw [abs_sub_comm]
      rw [show -σ*Y (κ n) t ω - -σ*B t ω = -σ*(Y (κ n) t ω-B t ω) by ring,
        abs_mul,abs_neg,abs_of_nonneg hσ]
      have h := (lt_div_iff₀ (by positivity : 0<σ+1)).mp (hn t ht)
      linarith [abs_nonneg (Y (κ n) t ω-B t ω)]
    exact ⟨H,fun t => (Huni t).tendsto_at (mem_Iic.mpr le_rfl),Huni⟩
  obtain ⟨G₀,hG₀m,hG₀⟩ := Bridges.measurableCompactUniformVersion Q F Iic hFm hUX
  let G (t : ℝ≥0) (ω : Ω') := if t=0 then 0 else G₀ t ω
  refine ⟨v,Ω',mΩ',Q,hQ,hι.comp hκ,hv,F,G,hF,hFm,?_,?_,ae_all_iff.mpr hA,?_,hM⟩
  · intro t
    by_cases h : t=0
    · simpa [G,h] using (measurable_const : Measurable (fun _ : Ω' => (0:ℝ)))
    · simpa [G,h] using hG₀m t
  · funext ω; simp [G]
  · filter_upwards [hG₀] with ω hw
    have hz : G₀ 0 ω=0 := by
      have H := (hw 0).tendsto_at (mem_Iic.mpr (le_rfl : (0:ℝ≥0)≤0))
      rw [show (fun n => F n 0 ω)=(fun _=>0) from funext fun n => congrFun (hF n).start_zero ω] at H
      exact tendsto_nhds_unique H tendsto_const_nhds
    have he : (fun t => G t ω)=fun t=>G₀ t ω := by
      funext t
      by_cases ht : t=0
      · subst t; simp [G,hz]
      · simp [G,ht]
    rwa [he]
