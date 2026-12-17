-- Prove2me | solution 1 for SwitchbackFLD.conditional_demand_at_measurable_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:41:42.243892+00:00
-- url     : https://prove2.me/submissions/8e4be93d-9390-4b70-b4a7-930feaf8bd89

import Mathlib
open MeasureTheory Filter Topology Set

private theorem finite_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (g v : Ω → ℝ) (hg : Measurable g) (hv : Measurable v)
    (W : ℝ → ℝ → ℝ) (hW : ∀ p, Measurable (fun y => W y p))
    (H : ℝ) (bound : ∀ᵐ y ∂ν, ∀ p, |W y p| ≤ H)
    (rect : ∀ p A, MeasurableSet A → μ.real {ω | g ω ∈ A ∧ p ≤ v ω} = ∫ y in A, W y p ∂ν)
    (b : SimpleFunc ℝ ℝ) : μ.real {ω | b (g ω) ≤ v ω} = ∫ y, W y (b y) ∂ν := by
  classical
  let A (p : ℝ) := b ⁻¹' {p}
  let D (p : ℝ) := {ω | g ω ∈ A p ∧ p ≤ v ω}
  have hA (p) : MeasurableSet (A p) := b.measurableSet_fiber p
  have hD (p) : MeasurableSet (D p) := (hg (hA p)).inter (measurableSet_le measurable_const hv)
  have unionA : (⋃ p ∈ b.range, A p) = univ := eq_univ_of_forall fun y => mem_iUnion₂.mpr ⟨b y,b.mem_range_self _,rfl⟩
  have unionD : {ω | b (g ω) ≤ v ω} = ⋃ p ∈ b.range, D p := by
    ext ω; constructor
    · exact fun h => mem_iUnion₂.mpr ⟨_,b.mem_range_self (g ω),rfl,h⟩
    · intro h; obtain ⟨p,_,hp,hv⟩ := mem_iUnion₂.mp h
      change b (g ω) = p at hp
      change b (g ω) ≤ v ω
      rw [hp];exact hv
  have integ : Integrable (fun y => W y (b y)) ν :=
    (integrable_const H).mono' ((b.measurable_bind (fun p y => W y p) hW).aestronglyMeasurable)
      (bound.mono fun y hy => hy _)
  rw [unionD,measureReal_biUnion_finset]
  · rw [← setIntegral_univ (μ:=ν) (f:=fun y => W y (b y)),← unionA,integral_biUnion_finset]
    · apply Finset.sum_congr rfl; intro p _
      rw [show μ.real (D p) = _ from rect p (A p) (hA p)]
      exact setIntegral_congr_fun (hA p) fun y (hy : b y = p) => by rw [hy]
    · exact fun p _ => hA p
    · exact fun p _ q _ hpq => disjoint_left.mpr fun y (hy : b y=p) (hy' : b y=q) => hpq (hy.symm.trans hy')
    · exact fun _ _ => integ.integrableOn
  · exact fun p _ q _ hpq => disjoint_left.mpr fun ω hp hq => hpq (hp.1.symm.trans hq.1)
  · exact fun p _ => hD p

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (g v : Ω → ℝ) (hg : Measurable g) (hv : Measurable v)
    (W : ℝ → ℝ → ℝ) (hW : ∀ p, Measurable (fun y => W y p))
    (H : ℝ) (bound : ∀ᵐ y ∂ν, ∀ p, |W y p| ≤ H)
    (rect : ∀ p A, MeasurableSet A → μ.real {ω | g ω ∈ A ∧ p ≤ v ω} = ∫ y in A, W y p ∂ν)
    (z : ℝ → ℝ) (hz : Measurable z) (hpos : ∀ y, 0 ≤ z y)
    (hc : ∀ᵐ y ∂ν, ContinuousAt (W y) (z y)) :
    AEStronglyMeasurable (fun y => W y (z y)) ν ∧
    μ.real {ω | z (g ω) ≤ v ω} = ∫ y, W y (z y) ∂ν := by
  classical
  let Z := fun y => ENNReal.ofReal (z y)
  have hZ : Measurable Z := hz.ennreal_ofReal
  let b (n : ℕ) := (SimpleFunc.eapprox Z n).map ENNReal.toReal
  have leZ (n y) : SimpleFunc.eapprox Z n y ≤ Z y := by
    exact (le_iSup (fun k => SimpleFunc.eapprox Z k y) n).trans_eq (SimpleFunc.iSup_eapprox_apply hZ y)
  have hb (n y) : b n y ≤ z y := by
    simpa [b,Z,ENNReal.toReal_ofReal (hpos y)] using ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (leZ n y)
  have lim (y) : Tendsto (fun n => b n y) atTop (𝓝 (z y)) := by
    simpa [b,Z,ENNReal.toReal_ofReal (hpos y),Function.comp_def] using
      (ENNReal.continuousAt_toReal (x:=Z y) ENNReal.ofReal_ne_top).tendsto.comp (SimpleFunc.tendsto_eapprox hZ y)
  have hm (n) : Measurable (fun y => W y (b n y)) := (b n).measurable_bind (fun p y => W y p) hW
  have lc : ∀ᵐ y ∂ν, Tendsto (fun n => W y (b n y)) atTop (𝓝 (W y (z y))) := hc.mono fun y hy => hy.tendsto.comp (lim y)
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hm n).aestronglyMeasurable) lc,?_⟩
  have right := tendsto_integral_of_dominated_convergence (fun _ => H) (fun n => (hm n).aestronglyMeasurable)
    (integrable_const H) (fun n => bound.mono fun y hy => hy (b n y)) lc
  let D (n : ℕ) := {ω | b n (g ω) ≤ v ω}
  let Dlim := {ω | z (g ω) ≤ v ω}
  have hD n : MeasurableSet (D n) := measurableSet_le ((b n).measurable.comp hg) hv
  have hL : MeasurableSet Dlim := measurableSet_le (hz.comp hg) hv
  let I (s : Set Ω) := s.indicator (fun _ => (1:ℝ))
  have left := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n => I (D n)) (f:=I Dlim) (fun _ => (1:ℝ))
    (fun n => (measurable_const.indicator (hD n)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun ω => by by_cases h : ω ∈ D n <;> simp [I,h])
    (Filter.Eventually.of_forall fun ω => by
      by_cases h : z (g ω) ≤ v ω
      · apply tendsto_const_nhds.congr; intro n
        simp [I,show ω ∈ D n from (hb n _).trans h, show ω ∈ Dlim from h]
      · apply tendsto_const_nhds.congr'
        filter_upwards [(lim (g ω)).eventually_const_lt (lt_of_not_ge h)] with n hn
        simp [I,show ω ∉ D n from not_le.mpr hn,show ω ∉ Dlim from h])
  have ident (s : Set Ω) (hs : MeasurableSet s) : (∫ ω, I s ω ∂μ) = μ.real s := by
    rw [show I s = _ from rfl, integral_indicator hs];simp
  simp only [ident _ (hD _),ident _ hL] at left
  exact tendsto_nhds_unique left (right.congr fun n => (finite_cut μ ν g v hg hv W hW H bound rect (b n)).symm)
