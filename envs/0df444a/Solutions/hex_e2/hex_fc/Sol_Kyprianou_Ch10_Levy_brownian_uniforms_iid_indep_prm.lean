-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.brownian_uniforms_iid_indep_prm
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T16:58:06.944903+00:00
-- url     : https://prove2.me/submissions/9fd43271-0066-45ed-b586-c2d8d8fa221e

import Theorems.hex_43.hex_84.Thm_Kyprianou_Ch10_Levy_brownian_increments_iid_normal_indep_prm
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped Topology NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.solution
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    (hBN : ProbabilityTheory.Indep
      (⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance)
      (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ U : ℕ → Ω₀ → ℝ,
      (∀ n, Measurable (U n)) ∧
      ProbabilityTheory.iIndepFun U P ∧
      (∀ n, ProbabilityTheory.HasLaw (U n)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) P) ∧
      ProbabilityTheory.Indep
        (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)
        (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
          MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by
  classical
  -- The Brownian increments from U1, and the Gaussian CDF `Φ`.
  obtain ⟨Z, hZmeas, hZindep, hZlaw, hZN⟩ :=
    Kyprianou.Ch10.Levy.brownian_increments_iid_normal_indep_prm hBN
  set G : Measure ℝ := ProbabilityTheory.gaussianReal 0 1 with hGdef
  haveI : IsProbabilityMeasure G := by rw [hGdef]; infer_instance
  set Φ : ℝ → ℝ := ⇑(ProbabilityTheory.cdf G) with hΦdef
  have hΦmono : Monotone Φ := ProbabilityTheory.monotone_cdf G
  have hΦmeas : Measurable Φ := hΦmono.measurable
  -- Every set of positive Lebesgue measure has positive Gaussian mass.
  have hGpos : ∀ s : Set ℝ, 0 < volume s → 0 < G s := by
    intro s hs
    by_contra hcon
    push_neg at hcon
    have h0 : G s = 0 := le_antisymm hcon zero_le
    have hvol0 : volume s = 0 :=
      ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    exact absurd hvol0 (ne_of_gt hs)
  have hΦy : ∀ y, Φ y = (G (Set.Iic y)).toReal :=
    fun y => ProbabilityTheory.cdf_eq_real G y
  -- `Φ` takes values strictly inside `(0, 1)`.
  have hΦ01 : ∀ y, 0 < Φ y ∧ Φ y < 1 := by
    intro y
    have hIcc : (0 : ℝ≥0∞) < G (Set.Icc (y - 1) y) :=
      hGpos _ (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith))
    have hIoc : (0 : ℝ≥0∞) < G (Set.Ioc y (y + 1)) :=
      hGpos _ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith))
    have hIic : (0 : ℝ≥0∞) < G (Set.Iic y) :=
      lt_of_lt_of_le hIcc (measure_mono (fun x hx => hx.2))
    have hIoi : (0 : ℝ≥0∞) < G (Set.Ioi y) :=
      lt_of_lt_of_le hIoc (measure_mono (fun x hx => hx.1))
    have hsum : G (Set.Iic y) + G (Set.Ioi y) = 1 := by
      have hunion : Set.Iic y ∪ Set.Ioi y = Set.univ := by
        ext x
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ]
        exact iff_of_true (by
          by_cases hle : x ≤ y
          · exact Or.inl hle
          · exact Or.inr (not_le.mp hle)) trivial
      have hdisj : Disjoint (Set.Iic y) (Set.Ioi y) :=
        Set.disjoint_left.mpr (fun x (hx1 : x ≤ y) (hx2 : y < x) =>
          absurd (lt_of_lt_of_le hx2 hx1) (lt_irrefl y))
      rw [← measure_union hdisj measurableSet_Ioi, hunion, measure_univ]
    constructor
    · rw [hΦy y]
      exact ENNReal.toReal_pos (ne_of_gt hIic) (measure_ne_top G _)
    · rw [hΦy y]
      have hlt : G (Set.Iic y) < 1 := by
        have h := ENNReal.lt_add_right (a := G (Set.Iic y)) (b := G (Set.Ioi y))
          (measure_ne_top G _) (ne_of_gt hIoi)
        rwa [hsum] at h
      have h := (ENNReal.toReal_lt_toReal (measure_ne_top G _)
        ENNReal.one_ne_top).mpr hlt
      rwa [ENNReal.toReal_one] at h
  -- `Φ` is strictly monotone: an interval has positive Gaussian mass.
  have hΦstrict : StrictMono Φ := by
    intro a b hab
    have hIoc : G (Set.Ioc a b) = ENNReal.ofReal (Φ b - Φ a) := by
      have h := StieltjesFunction.measure_Ioc (ProbabilityTheory.cdf G) a b
      rwa [ProbabilityTheory.measure_cdf G] at h
    have hvol : (0 : ℝ≥0∞) < volume (Set.Ioc a b) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hGpos2 : 0 < G (Set.Ioc a b) := hGpos _ hvol
    have hof : 0 < ENNReal.ofReal (Φ b - Φ a) := hIoc ▸ hGpos2
    have hpos := ENNReal.ofReal_pos.mp hof
    linarith
  -- `Φ` is continuous: the Gaussian has no atoms.
  have hΦcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro y
    have hleft : Function.leftLim Φ y = Φ y := by
      have hsing : G {y} = ENNReal.ofReal (Φ y - Function.leftLim Φ y) := by
        have h := StieltjesFunction.measure_singleton (ProbabilityTheory.cdf G) y
        rwa [ProbabilityTheory.measure_cdf G] at h
      have h0 : G {y} = 0 :=
        ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
          Real.volume_singleton
      rw [h0] at hsing
      have hle : Φ y - Function.leftLim Φ y ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hsing.symm
      have hge : Function.leftLim Φ y ≤ Φ y := hΦmono.leftLim_le le_rfl
      linarith
    have hright : Function.rightLim Φ y = Φ y :=
      StieltjesFunction.rightLim_eq (ProbabilityTheory.cdf G) y
    exact (hΦmono.continuousAt_iff_leftLim_eq_rightLim).mpr
      (hleft.trans hright.symm)
  -- The internal Gaussian quantile.
  set q : ℝ → ℝ := fun u =>
    if u ∈ Set.Ioo (0 : ℝ) 1 then sInf {x | u ≤ Φ x} else 0 with hqdef
  have hqval : ∀ u ∈ Set.Ioo (0 : ℝ) 1, q u = sInf {x | u ≤ Φ x} := by
    intro u hu
    show (if u ∈ Set.Ioo (0 : ℝ) 1 then sInf {x | u ≤ Φ x} else 0)
      = sInf {x | u ≤ Φ x}
    exact if_pos hu
  have hsetne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, {x : ℝ | u ≤ Φ x}.Nonempty := by
    intro u hu
    have hlim : ∀ᶠ x in Filter.atTop, u < Φ x :=
      (ProbabilityTheory.tendsto_cdf_atTop G).eventually (Ioi_mem_nhds hu.2)
    obtain ⟨x, hx⟩ := hlim.exists
    exact ⟨x, le_of_lt hx⟩
  have hsetbb : ∀ u ∈ Set.Ioo (0 : ℝ) 1, BddBelow {x : ℝ | u ≤ Φ x} := by
    intro u hu
    have hlim : ∀ᶠ x in Filter.atBot, Φ x < u :=
      (ProbabilityTheory.tendsto_cdf_atBot G).eventually (Iio_mem_nhds hu.1)
    obtain ⟨a, ha⟩ := hlim.exists
    refine ⟨a, ?_⟩
    intro x hx
    by_contra hlt
    push_neg at hlt
    have hle : Φ x ≤ Φ a := hΦmono hlt.le
    exact absurd (lt_of_le_of_lt hle ha) (not_lt_of_ge hx)
  -- Quantile inversion, by squeezing from above and from below (continuity).
  have hΦq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Φ (q u) = u := by
    intro u hu
    have hne := hsetne u hu
    have hbb := hsetbb u hu
    have hseq : ∀ n : ℕ, ∃ z ∈ {x : ℝ | u ≤ Φ x},
        z < sInf {x : ℝ | u ≤ Φ x} + ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      exact exists_lt_of_csInf_lt hne (by
        have hlt2 := lt_add_of_pos_right
          (sInf {x : ℝ | u ≤ Φ x}) hpos
        linarith)
    choose z hzS hzlt using hseq
    have hQle : ∀ n, sInf {x : ℝ | u ≤ Φ x} ≤ z n :=
      fun n => csInf_le hbb (hzS n)
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      exact tendsto_atTop_add_const_right Filter.atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hupper : Filter.Tendsto
        (fun n : ℕ => sInf {x : ℝ | u ≤ Φ x} + ((n : ℝ) + 1)⁻¹)
        Filter.atTop (𝓝 (sInf {x : ℝ | u ≤ Φ x})) := by
      simpa using tendsto_const_nhds.add h1
    have hztend : Filter.Tendsto z Filter.atTop
        (𝓝 (sInf {x : ℝ | u ≤ Φ x})) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hupper
        (fun n => hQle n)
        (fun n => (hzlt n).le)
    have hcont : ContinuousAt Φ (sInf {x : ℝ | u ≤ Φ x}) := hΦcont.continuousAt
    have hge : u ≤ Φ (sInf {x : ℝ | u ≤ Φ x}) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds
        (hcont.tendsto.comp hztend)
        (fun n => hzS n)
    have hw : Filter.Tendsto
        (fun n : ℕ => sInf {x : ℝ | u ≤ Φ x} - ((n : ℝ) + 1)⁻¹)
        Filter.atTop (𝓝 (sInf {x : ℝ | u ≤ Φ x})) := by
      simpa using tendsto_const_nhds.sub h1
    have hwlt : ∀ n : ℕ, Φ (sInf {x : ℝ | u ≤ Φ x} - ((n : ℝ) + 1)⁻¹) < u := by
      intro n
      by_contra hcon
      push_neg at hcon
      have hmem : (sInf {x : ℝ | u ≤ Φ x} - ((n : ℝ) + 1)⁻¹) ∈
          {x : ℝ | u ≤ Φ x} := hcon
      have hle2 := csInf_le hbb hmem
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by
        rw [inv_pos]
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      linarith
    have hle : Φ (sInf {x : ℝ | u ≤ Φ x}) ≤ u :=
      le_of_tendsto_of_tendsto'
        (hcont.tendsto.comp hw) tendsto_const_nhds
        (fun n => (hwlt n).le)
    have hEq : Φ (sInf {x : ℝ | u ≤ Φ x}) = u := le_antisymm hle hge
    rw [hqval u hu]
    exact hEq
  -- Preimage of an interval under `Φ` is an interval under `q`.
  have hpreIic : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Φ ⁻¹' Set.Iic x = Set.Iic (q x) := by
    intro x hx
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      have hlt2 := hΦstrict hlt
      rw [hΦq x hx] at hlt2
      linarith
    · intro h
      calc Φ y ≤ Φ (q x) := hΦmono h
        _ = x := hΦq x hx
  refine ⟨fun n => Φ ∘ Z n, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hΦmeas.comp (hZmeas n)
  · exact hZindep.comp (fun _ => Φ) (fun _ => hΦmeas)
  · intro n
    refine ⟨(hΦmeas.comp (hZmeas n)).aemeasurable, ?_⟩
    apply MeasureTheory.Measure.ext_of_Iic
    intro x
    have hLHS : P.map (Φ ∘ Z n) (Set.Iic x)
        = P ((Z n) ⁻¹' (Φ ⁻¹' Set.Iic x)) := by
      rw [MeasureTheory.Measure.map_apply (hΦmeas.comp (hZmeas n)) measurableSet_Iic,
        Set.preimage_comp]
    have hRHS : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Iic x)
        = volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x) := by
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
    rw [hLHS, hRHS]
    by_cases hx0 : x ≤ 0
    · have hpre : Φ ⁻¹' Set.Iic x = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun y hy => by
          have hy' : Φ y ≤ x := hy
          exact absurd hy' (not_le_of_gt (lt_of_le_of_lt hx0 (hΦ01 y).1)))
      rw [hpre, Set.preimage_empty, measure_empty]
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨h0, _⟩, hyx⟩
        linarith
      rw [hset, measure_empty]
    · by_cases hx1 : x < 1
      · have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hx0, hx1⟩
        rw [hpreIic x hx01]
        rw [← MeasureTheory.Measure.map_apply (hZmeas n) measurableSet_Iic,
          (hZlaw n).map_eq, ← ProbabilityTheory.ofReal_cdf G (q x), ← hΦdef,
          hΦq x hx01]
        have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x = Set.Ioc (0 : ℝ) x := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
          constructor
          · intro ⟨⟨h0, _⟩, hyx⟩; exact ⟨h0, hyx⟩
          · intro ⟨h0, hyx⟩; exact ⟨⟨h0, lt_of_le_of_lt hyx hx1⟩, hyx⟩
        rw [hset, Real.volume_Ioc]
        simp [sub_zero]
      · have hx1' : (1 : ℝ) ≤ x := le_of_not_gt hx1
        have hpre : Φ ⁻¹' Set.Iic x = Set.univ :=
          Set.eq_univ_of_forall (fun y => le_trans (hΦ01 y).2.le hx1')
        rw [hpre, Set.preimage_univ, measure_univ]
        have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x = Set.Ioo (0 : ℝ) 1 :=
          Set.inter_eq_left.mpr (fun y hy => le_trans hy.2.le hx1')
        rw [hset, Real.volume_Ioo]
        simp
  · have hUle : (⨆ n : ℕ, MeasurableSpace.comap (Φ ∘ Z n) inferInstance) ≤
        (⨆ n : ℕ, MeasurableSpace.comap (Z n) inferInstance) := by
      apply iSup_le
      intro n
      exact le_trans
        (MeasurableSpace.comap_le_comap_of_eq_comp Φ hΦmeas
          (rfl : (Φ ∘ Z n) = Φ ∘ Z n))
        (le_iSup (fun n => MeasurableSpace.comap (Z n) inferInstance) n)
    exact ProbabilityTheory.indep_of_indep_of_le hZN hUle le_rfl

end Levy
end Ch10
end Kyprianou
