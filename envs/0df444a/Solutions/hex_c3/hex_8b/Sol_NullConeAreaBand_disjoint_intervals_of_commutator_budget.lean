-- Prove2me | solution 1 for NullConeAreaBand.disjoint_intervals_of_commutator_budget
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T17:51:51.041137+00:00
-- url     : https://prove2.me/submissions/2245f1c3-b1da-443d-92de-cea1285a8566

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set Filter ProbabilityTheory

noncomputable section

namespace LocalProof

theorem disjoint_intervals_of_atomless_area (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hnoatom : ∀ x : ℝ, ν {x} = 0) :
    ∃ b : ℕ → ℝ, Pairwise (fun i j => Disjoint (Ioc (b i) (b (i + 1))) (Ioc (b j) (b (j + 1)))) ∧
      ∀ i, ν (Ioc (b i) (b (i + 1))) ≠ 0 := by
  have hcont : Continuous (cdf ν : ℝ → ℝ) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have hzero := hnoatom x
    rw [← measure_cdf ν, StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hzero
    exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (sub_nonpos.mp hzero)
  have hvalue (p : ℝ) (h₀ : 0 < p) (h₁ : p < 1) : ∃ x : ℝ, cdf ν x = p := by
    have below : (fun x => cdf ν x) ≤ᶠ[atBot] (fun _ => p) :=
      ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h₀)).mono fun _ hx => le_of_lt hx
    have above : (fun _ => p) ≤ᶠ[atTop] (fun x => cdf ν x) :=
      ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h₁)).mono fun _ hx => le_of_lt hx
    exact intermediate_value_univ₂_eventually₂ hcont continuous_const below above
  let mass (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)
  have hmass_mono : StrictMono mass := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    dsimp [mass]
    rw [pow_succ (1 / 2 : ℝ) (n + 1)]
    linarith
  have hexists (n : ℕ) : ∃ b : ℝ, cdf ν b = mass n := by
    apply hvalue
    · exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
    · exact sub_lt_self _ (by positivity)
  choose b hb using hexists
  have hmono : StrictMono b := by
    intro i j hij
    by_contra! horder
    have h := monotone_cdf ν horder
    rw [hb j, hb i] at h
    exact (not_le_of_gt (hmass_mono hij)) h
  have hsep {i j : ℕ} (hij : i < j) :
      Disjoint (Ioc (b i) (b (i + 1))) (Ioc (b j) (b (j + 1))) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact (not_lt_of_ge (hi.2.trans (hmono.monotone (Nat.succ_le_of_lt hij)))) hj.1
  refine ⟨b, ?_, ?_⟩
  · intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hsep h
    · exact (hsep h).symm
  · intro i
    have hpos : cdf ν (b i) < cdf ν (b (i + 1)) := by
      simpa only [hb] using hmass_mono (Nat.lt_succ_self i)
    rw [← measure_cdf ν, StieltjesFunction.measure_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpos)).ne'

theorem admitted_ac_mass_at_least_margin {α : Type*} [MeasurableSpace α]
    (reference retained rejected error spectralBase : Measure α)
    [IsFiniteMeasure reference] [IsFiniteMeasure retained]
    [IsFiniteMeasure rejected] [IsFiniteMeasure error] [SigmaFinite spectralBase]
    (hreference : reference ≪ spectralBase)
    (hdom : reference ≤ retained + rejected + error) :
    reference.real univ - rejected.real univ - error.real univ ≤
      (spectralBase.withDensity (retained.rnDeriv spectralBase)).real univ := by
  rcases retained.mutuallySingular_singularPart spectralBase with ⟨s, hs, hsing, hbase⟩
  have href : reference s = reference univ := by
    have hsum := measure_add_measure_compl (μ := reference) hs
    simpa only [hreference hbase, add_zero] using hsum
  have hret : retained s = (spectralBase.withDensity (retained.rnDeriv spectralBase)) s := by
    conv_lhs => rw [retained.haveLebesgueDecomposition_add spectralBase]
    rw [Measure.add_apply, hsing, zero_add]
  have hmeasure : reference.real s ≤ (retained + rejected + error).real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hdom s)
  rw [measureReal_add_apply, measureReal_add_apply] at hmeasure
  have hrefReal : reference.real s = reference.real univ := congrArg ENNReal.toReal href
  have hretReal :
      retained.real s = (spectralBase.withDensity (retained.rnDeriv spectralBase)).real s :=
    congrArg ENNReal.toReal hret
  rw [hrefReal, hretReal] at hmeasure
  linarith [measureReal_mono (μ := spectralBase.withDensity (retained.rnDeriv spectralBase))
    (subset_univ s), measureReal_mono (μ := rejected) (subset_univ s),
    measureReal_mono (μ := error) (subset_univ s)]

theorem disjoint_intervals_of_commutator_budget
    (reference retained rejected error : Measure ℝ)
    [IsFiniteMeasure reference] [IsFiniteMeasure retained]
    [IsFiniteMeasure rejected] [IsFiniteMeasure error]
    (hreference : reference ≪ volume)
    (hdom : reference ≤ retained + rejected + error)
    (hmargin : rejected.real univ + error.real univ < reference.real univ) :
    ∃ b : ℕ → ℝ,
      Pairwise (fun i j => Disjoint (Ioc (b i) (b (i + 1))) (Ioc (b j) (b (j + 1)))) ∧
      ∀ i, retained (Ioc (b i) (b (i + 1))) ≠ 0 := by
  let ac := volume.withDensity (retained.rnDeriv volume)
  have hlow : reference.real univ - rejected.real univ - error.real univ ≤ ac.real univ :=
    admitted_ac_mass_at_least_margin reference retained rejected error volume hreference hdom
  have hac : ac ≠ 0 := by
    intro h
    simp only [h, measureReal_zero, Pi.zero_apply] at hlow
    linarith
  let fin : FiniteMeasure ℝ := ⟨ac, Measure.withDensity.instIsFiniteMeasure⟩
  have hfin : fin ≠ 0 := by
    intro h
    exact hac (congrArg FiniteMeasure.toMeasure h)
  let prob := fin.normalize
  have hnorm : (prob : Measure ℝ) = fin.mass⁻¹ • ac :=
    fin.toMeasure_normalize_eq_of_nonzero hfin
  have ha : (prob : Measure ℝ) ≪ ac := by
    rw [hnorm]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hnoatom (x : ℝ) : (prob : Measure ℝ) {x} = 0 := by
    exact ha (withDensity_absolutelyContinuous volume _ (measure_singleton x))
  obtain ⟨b, hpair, hmass⟩ := disjoint_intervals_of_atomless_area (prob : Measure ℝ) hnoatom
  refine ⟨b, hpair, fun i hzero => hmass i ?_⟩
  have hle : ac ≤ retained := retained.withDensity_rnDeriv_le volume
  exact ha (Measure.absolutelyContinuous_of_le hle hzero)

end LocalProof

theorem solution
    (reference retained rejected error : Measure ℝ)
    [IsFiniteMeasure reference] [IsFiniteMeasure retained]
    [IsFiniteMeasure rejected] [IsFiniteMeasure error]
    (hreference : reference ≪ volume)
    (hdom : reference ≤ retained + rejected + error)
    (hmargin : rejected.real univ + error.real univ < reference.real univ) :
    ∃ b : ℕ → ℝ,
      Pairwise (fun i j => Disjoint (Ioc (b i) (b (i + 1))) (Ioc (b j) (b (j + 1)))) ∧
      ∀ i, retained (Ioc (b i) (b (i + 1))) ≠ 0 := by
  exact LocalProof.disjoint_intervals_of_commutator_budget reference retained rejected error hreference hdom hmargin
