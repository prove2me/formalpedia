-- Prove2me | solution 1 for survivingBivariateLawKernelAnalyticInputsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:10:24.24546+00:00
-- url     : https://prove2.me/submissions/af0d62d3-eced-40fb-bcd1-aa3be5626775

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Group
open Set Filter MeasureTheory
open scoped Topology NNReal Interval ENNReal
set_option autoImplicit false

private theorem bivariateComplexLaplaceProductUnderConvolutionV1
    (μ ν : Measure (NNReal × NNReal)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b : ℂ) :
    (∫ y, Complex.exp (-(a * (↑(y.1:ℝ):ℂ) + b * (↑(y.2:ℝ):ℂ)))
        ∂(Measure.map (fun z : (NNReal × NNReal) × (NNReal × NNReal) => z.1 + z.2) (μ.prod ν))) =
      (∫ y, Complex.exp (-(a * (↑(y.1:ℝ):ℂ) + b * (↑(y.2:ℝ):ℂ))) ∂μ) *
      (∫ y, Complex.exp (-(a * (↑(y.1:ℝ):ℂ) + b * (↑(y.2:ℝ):ℂ))) ∂ν) := by
  let f (y : NNReal × NNReal) : ℂ :=
    Complex.exp (-(a * (↑(y.1:ℝ):ℂ) + b * (↑(y.2:ℝ):ℂ)))
  change (∫ y, f y ∂(Measure.map (fun z : _ × _ => z.1 + z.2) (μ.prod ν))) = _
  have hm : Measurable f := by dsimp only [f]; fun_prop
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp [f]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem rightContinuousComplexSemigroupContinuousExtensionV1
    (g : ℝ → ℂ)
    (h0 : g 0 = 1) (hc : ContinuousWithinAt g (Ici 0) 0)
    (hm : ∀ s t, 0 ≤ s → 0 ≤ t → g (s+t) = g s * g t) :
    Continuous (fun t : ℝ => g (max t 0)) := by
  let G (t : ℝ) := g (max t 0)
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : 0 ≤ t
  · have hright : ContinuousWithinAt G (Ici t) t := by
      have hS : Tendsto (fun s : ℝ => s-t) (𝓝[Ici t] t) (𝓝[Ici 0] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · have hh : Continuous (fun s : ℝ => s-t) := by fun_prop
          have h := (hh.continuousAt (x := t)).continuousWithinAt (s := Ici t)
          simpa only [sub_self] using h.tendsto
        · have he : ∀ᶠ s : ℝ in 𝓝[Ici t] t, s ∈ Ici t := self_mem_nhdsWithin
          exact he.mono (fun s hs => mem_Ici.mpr (sub_nonneg.mpr (show _ ≤ _ from hs)))
      have h1 := hc.tendsto.comp hS
      have hh : Tendsto (fun s : ℝ => g t * g (s-t)) (𝓝[Ici t] t) (𝓝 (g t * g 0)) :=
        tendsto_const_nhds.mul h1
      have hLimit : g t * g 0 = G t := by simp [h0,G,max_eq_left ht]
      rw [hLimit] at hh
      unfold ContinuousWithinAt
      apply hh.congr'
      filter_upwards [@self_mem_nhdsWithin ℝ _ t (Ici t)] with s hs
      have hst : t ≤ s := hs
      dsimp only [G]
      rw [max_eq_left (ht.trans hst), ← hm t (s-t) ht (sub_nonneg.mpr hst)]
      congr 1 <;> ring
    have hleft : ContinuousWithinAt G (Iic t) t := by
      rcases ht.eq_or_lt with ht0 | htpos
      · subst t
        apply (continuousWithinAt_const (b := g 0)).congr
        · intro s hs
          exact congrArg g (max_eq_right (mem_Iic.mp hs))
        · simp [G]
      · have hS : Tendsto (fun s : ℝ => t-s) (𝓝[Iic t] t) (𝓝[Ici 0] 0) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_, ?_⟩
          · have hh : Continuous (fun s : ℝ => t-s) := by fun_prop
            have h := (hh.continuousAt (x := t)).continuousWithinAt (s := Iic t)
            simpa only [sub_self] using h.tendsto
          · have he : ∀ᶠ s : ℝ in 𝓝[Iic t] t, s ∈ Iic t := self_mem_nhdsWithin
            exact he.mono (fun s hs => mem_Ici.mpr (sub_nonneg.mpr (show _ ≤ _ from hs)))
        have h1 := hc.tendsto.comp hS
        have hN : ∀ᶠ s : ℝ in 𝓝[Iic t] t, g (t-s) ≠ 0 := by
          apply h1.eventually_ne
          rw [h0]
          exact one_ne_zero
        have hP : ∀ᶠ s : ℝ in 𝓝[Iic t] t, s ∈ Ioi 0 :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htpos)
        have hL : Tendsto (fun s : ℝ => g t / g (t-s)) (𝓝[Iic t] t) (𝓝 (g t / g 0)) :=
          tendsto_const_nhds.div h1 (h0 ▸ one_ne_zero)
        have hLimit : g t / g 0 = G t := by simp [h0,G,max_eq_left htpos.le]
        rw [hLimit] at hL
        unfold ContinuousWithinAt
        apply hL.congr'
        filter_upwards [hN,hP,@self_mem_nhdsWithin ℝ _ t (Iic t)] with s hn hp hs
        have hs' : s ≤ t := hs
        have hp' : 0 ≤ s := le_of_lt hp
        dsimp only [G]
        rw [max_eq_left hp', eq_comm, eq_div_iff hn, ← hm s (t-s) hp' (sub_nonneg.mpr hs')]
        congr 1 <;> ring
    have hu := hleft.union hright
    rwa [Iic_union_Ici,continuousWithinAt_univ] at hu
  · have hn : t < 0 := lt_of_not_ge ht
    have hEq : (fun _ : ℝ => g 0) =ᶠ[𝓝 t] G := by
      filter_upwards [Iio_mem_nhds hn] with s hs
      exact congrArg g (max_eq_right (le_of_lt hs)).symm
    exact continuousAt_const.congr hEq

private theorem survivingBivariateLaplaceTransformContinuousAtZeroV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → NNReal × NNReal) (S : ℝ → Set Ω)
    (hY : ∀ t, Measurable (Y t)) (hS : ∀ t, MeasurableSet (S t))
    (hz : ∀ᵐ ω ∂P, Y 0 ω = (0,0) ∧ ω ∈ S 0 ∧
      ContinuousWithinAt (fun t => Y t ω) (Ici 0) 0 ∧
      ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, ω ∈ S t)
    (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) :
    let G (t : ℝ) := ∫ ω, (S t).indicator (fun ω =>
      Complex.exp (-(a * (↑((Y t ω).1:ℝ):ℂ) + b * (↑((Y t ω).2:ℝ):ℂ)))) ω ∂P
    G 0 = 1 ∧ ContinuousWithinAt G (Ici 0) 0 := by
  classical
  let f (x : NNReal × NNReal) : ℂ := Complex.exp
    (-(a * (↑(x.1:ℝ):ℂ) + b * (↑(x.2:ℝ):ℂ)))
  let F (t : ℝ) := (S t).indicator (fun ω => f (Y t ω))
  change (∫ ω, F 0 ω ∂P) = 1 ∧ ContinuousWithinAt (fun t => ∫ ω, F t ω ∂P) (Ici 0) 0
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hF : ∀ t, Measurable (F t) := fun t => (hf.measurable.comp (hY t)).indicator (hS t)
  have h0 : ∀ᵐ ω ∂P, F 0 ω = 1 := by
    filter_upwards [hz] with ω hw
    simp [F,indicator_of_mem hw.2.1,hw.1,f]
  have h1 : (∫ ω, F 0 ω ∂P) = 1 := by
    rw [integral_congr_ae h0]
    simp
  refine ⟨h1,?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall (fun t => (hF t).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => Eventually.of_forall (fun ω => by
      by_cases hs : ω ∈ S t
      · rw [show F t ω = f (Y t ω) from indicator_of_mem hs _]
        dsimp only [f]
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp only [Complex.neg_re, Complex.add_re, Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,mul_zero,sub_zero,neg_nonpos]
        exact add_nonneg (mul_nonneg ha (Y t ω).1.2) (mul_nonneg hb (Y t ω).2.2)
      · rw [show F t ω = 0 from indicator_of_notMem hs _]
        simp))
  · exact integrable_const _
  · filter_upwards [hz,h0] with ω hw hzero
    have hq : Tendsto (fun t => f (Y t ω)) (𝓝[Ici 0] 0) (𝓝 (F 0 ω)) := by
      have hL : f (Y 0 ω) = F 0 ω := by
        unfold F
        exact (indicator_of_mem hw.2.1 (fun u => f (Y 0 u))).symm
      rw [← hL]
      exact hf.continuousAt.tendsto.comp hw.2.2.1.tendsto
    apply hq.congr'
    filter_upwards [hw.2.2.2] with t ht
    unfold F
    exact (indicator_of_mem ht (fun u => f (Y t u))).symm

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → NNReal × NNReal) (S : ℝ → Set Ω)
    (hY : ∀ t, Measurable (Y t)) (hS : ∀ t, MeasurableSet (S t))
    (hz : ∀ᵐ ω ∂P, Y 0 ω = (0,0) ∧ ω ∈ S 0 ∧
      ContinuousWithinAt (fun t => Y t ω) (Ici 0) 0 ∧
      ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, ω ∈ S t)
    (hConv : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Measure.map (Y (s+t)) (P.restrict (S (s+t))) =
        Measure.map (fun z : (NNReal × NNReal) × (NNReal × NNReal) => z.1 + z.2)
          ((Measure.map (Y s) (P.restrict (S s))).prod
            (Measure.map (Y t) (P.restrict (S t))))) :
    let μ (t : ℝ) := Measure.map (Y (max t 0)) (P.restrict (S (max t 0)))
    let G (p : ℂ × ℂ) (t : ℝ) := ∫ y,
      Complex.exp (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ))) ∂μ t
    (∀ t, IsFiniteMeasure (μ t)) ∧ (∀ t, μ t univ ≤ 1) ∧
      μ 0 = Measure.dirac (0,0) ∧
      (∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re → Continuous (G p)) ∧
      (∀ p : ℂ × ℂ, ∀ s t, 0 ≤ s → 0 ≤ t → G p (s+t) = G p s * G p t) ∧
      (∀ p : ℂ × ℂ, ∀ t, 0 ≤ t →
        G p t = ∫ ω, (S t).indicator (fun ω => Complex.exp
          (-(p.1 * (↑((Y t ω).1:ℝ):ℂ) + p.2 * (↑((Y t ω).2:ℝ):ℂ)))) ω ∂P) := by
  classical
  dsimp only
  let μ₀ (t : ℝ) := Measure.map (Y t) (P.restrict (S t))
  let f (p : ℂ × ℂ) (y : NNReal × NNReal) := Complex.exp
    (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ)))
  let g (p : ℂ × ℂ) (t : ℝ) := ∫ y, f p y ∂μ₀ t
  change (∀ t, IsFiniteMeasure (μ₀ (max t 0))) ∧ (∀ t, μ₀ (max t 0) univ ≤ 1) ∧
      μ₀ (max 0 0) = Measure.dirac (0,0) ∧
      (∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re → Continuous (fun t => g p (max t 0))) ∧
      (∀ p : ℂ × ℂ, ∀ s t, 0 ≤ s → 0 ≤ t →
        g p (max (s+t) 0) = g p (max s 0) * g p (max t 0)) ∧ _
  have hFin (t : ℝ) : IsFiniteMeasure (μ₀ t) := by dsimp [μ₀]; infer_instance
  have hMass (t : ℝ) : μ₀ t univ ≤ 1 := by
    dsimp only [μ₀]
    rw [Measure.map_apply (hY t) MeasurableSet.univ, preimage_univ]
    exact ((Measure.restrict_le_self : P.restrict (S t) ≤ P) univ).trans_eq (by simp)
  have hzero : μ₀ 0 = Measure.dirac (0,0) := by
    have hEq : P.restrict (S 0) = P :=
      Measure.restrict_eq_self_of_ae_mem (hz.mono (fun _ hw => hw.2.1))
    dsimp only [μ₀]
    rw [hEq,Measure.map_congr (hz.mono (fun _ hw => hw.1))]
    simp
  have hForm (p : ℂ × ℂ) (t : ℝ) :
      g p t = ∫ ω, (S t).indicator (fun ω => f p (Y t ω)) ω ∂P := by
    have hf : Measurable (f p) := by dsimp [f]; fun_prop
    dsimp only [g,μ₀]
    rw [integral_map (hY t).aemeasurable hf.aestronglyMeasurable, integral_indicator (hS t)]
  have hMul (p : ℂ × ℂ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      g p (s+t) = g p s * g p t := by
    letI := hFin s
    letI := hFin t
    have hC : μ₀ (s+t) = Measure.map (fun z : (NNReal × NNReal) × (NNReal × NNReal) => z.1 + z.2)
      ((μ₀ s).prod (μ₀ t)) := hConv s t hs ht
    dsimp only [g]
    rw [hC]
    exact bivariateComplexLaplaceProductUnderConvolutionV1 (μ₀ s) (μ₀ t) p.1 p.2
  refine ⟨fun t => hFin _,fun t => hMass _,by simpa using hzero,?_,?_,?_⟩
  · intro p ha hb
    have hz' := survivingBivariateLaplaceTransformContinuousAtZeroV1 P Y S hY hS hz p.1 p.2 ha hb
    change (∫ ω, (S 0).indicator (fun ω => f p (Y 0 ω)) ω ∂P) = 1 ∧
      ContinuousWithinAt (fun t => ∫ ω, (S t).indicator (fun ω => f p (Y t ω)) ω ∂P)
        (Ici 0) 0 at hz'
    simp only [← hForm] at hz'
    exact rightContinuousComplexSemigroupContinuousExtensionV1 (g p) hz'.1 hz'.2 (hMul p)
  · intro p s t hs ht
    simpa only [max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht)] using hMul p s t hs ht
  · intro p t ht
    simpa only [max_eq_left ht] using hForm p t
