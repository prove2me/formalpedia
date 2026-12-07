-- Prove2me | solution 1 for Kyprianou.Ch10.Round14.eventual_exponential_measurable_and_bounded
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T00:17:10.624172+00:00
-- url     : https://prove2.me/submissions/9e9b09c7-505b-4da9-b630-41a1ed686320

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

namespace Kyprianou.Ch10.Round14.StreamB

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Multiplication on the extended nonnegative reals is monotone in the left factor. -/
theorem ennreal_mul_mono_left {a b : Mass} (h : a ≤ b) (c : Mass) : a * c ≤ b * c := by
  exact mul_le_mul_left h c

/-- A real-valued limit at infinity transfers to the nonnegative time axis. -/
theorem tendsto_atTop_of_tendsto_real {g : ℝ → ℝ} {p : ℝ}
    (h : Tendsto g atTop (nhds p)) :
    Tendsto (fun t : Time => g (t : ℝ)) (atTop : Filter Time) (nhds p) := by
  rw [Filter.tendsto_def]
  intro s hs
  have h2 : ∀ᶠ x in (atTop : Filter ℝ), g x ∈ s := h.eventually hs
  rcases Filter.eventually_atTop.1 h2 with ⟨A, hA⟩
  refine Filter.eventually_atTop.2 ⟨Real.toNNReal (max A 0), ?_⟩
  intro t ht
  have h1 : (Real.toNNReal (max A 0) : ℝ) ≤ (t : ℝ) := (NNReal.coe_le_coe).mpr ht
  have h2' : max A 0 ≤ (t : ℝ) := by
    rw [Real.toNNReal_of_nonneg (le_max_right _ _)] at h1
    exact h1
  exact hA (t : ℝ) (le_trans (le_max_left A 0) h2')

/-- The integer-time surrogate of the Exercise 10.1(ii) conclusion event is a
measurable set: the countable-time version of the event is a countable
intersection of measurable sets. -/
theorem measurable_eventual_exponential_at_integers
    (Y : CSBPRaw Ω) (c : Time) (amplitude threshold : Ω → Mass)
    (hamp : Measurable amplitude) (hthr : Measurable threshold) :
    MeasurableSet {omega | 0 < amplitude omega ∧ amplitude omega < ⊤ ∧ threshold omega < ⊤ ∧
      ∀ n : ℕ, threshold omega ≤ (n : Mass) →
        Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega} := by
  have hpos : MeasurableSet {omega | (0 : Mass) < amplitude omega} :=
    measurableSet_lt (f := fun _ : Ω => (0 : Mass)) (g := amplitude) measurable_const hamp
  have hfin : MeasurableSet {omega | amplitude omega < (⊤ : Mass)} :=
    measurableSet_lt (f := amplitude) (g := fun _ : Ω => (⊤ : Mass)) hamp measurable_const
  have hthr' : MeasurableSet {omega | threshold omega < (⊤ : Mass)} :=
    measurableSet_lt (f := threshold) (g := fun _ : Ω => (⊤ : Mass)) hthr measurable_const
  have hstep : ∀ n : ℕ, MeasurableSet {omega |
      threshold omega ≤ (n : Mass) →
        Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega} := by
    intro n
    have heq : MeasurableSet {omega |
        Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega} := by
      have hf : Measurable (Y.process (n : Time)) := Y.measurable_coordinate (n : Time)
      have hg : Measurable (fun omega : Ω =>
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega) :=
        hamp.const_mul (ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))))
      refine ((measurableSet_le (f := Y.process (n : Time))
        (g := fun omega : Ω =>
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega) hf hg).inter
        (measurableSet_le (f := fun omega : Ω =>
            ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega)
          (g := Y.process (n : Time)) hg hf)).congr ?_
      ext omega
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        exact le_antisymm h.1 h.2
      · intro h
        exact ⟨h.le, h.symm.le⟩
    have hlt : MeasurableSet {omega | (n : Mass) < threshold omega} :=
      measurableSet_lt (f := fun _ : Ω => (n : Mass)) (g := threshold) measurable_const hthr
    have hset : ({omega | threshold omega ≤ (n : Mass) →
        Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega}) =
        ({omega | (n : Mass) < threshold omega} ∪
        {omega | Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega}) := by
      ext omega
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        by_cases hc : threshold omega ≤ (n : Mass)
        · exact Or.inr (h hc)
        · exact Or.inl (lt_of_not_ge hc)
      · intro h
        rcases h with h | h
        · intro hc
          exact absurd hc (not_le_of_gt h)
        · intro _
          exact h
    rw [hset]
    exact hlt.union heq
  have hint : MeasurableSet (⋂ n : ℕ, {omega |
      threshold omega ≤ (n : Mass) →
        Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega}) :=
    MeasurableSet.iInter hstep
  have hEq : ({omega | 0 < amplitude omega ∧ amplitude omega < ⊤ ∧ threshold omega < ⊤ ∧
        ∀ n : ℕ, threshold omega ≤ (n : Mass) →
          Y.process (n : Time) omega =
            ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega}) =
      ({omega | (0 : Mass) < amplitude omega} ∩ {omega | amplitude omega < ⊤} ∩
        {omega | threshold omega < ⊤} ∩
        ⋂ n : ℕ, {omega | threshold omega ≤ (n : Mass) →
          Y.process (n : Time) omega =
            ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega}) := by
    ext omega
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [hEq]
  exact (hpos.inter hfin).inter hthr' |>.inter hint

/-- On the exponential tail the population mass is bounded by its amplitude and
tends to zero at infinity. -/
theorem eventual_exponential_bounded_and_vanishes
    (Y : CSBPRaw Ω) (c : Time) (amplitude threshold : Ω → Mass) (omega : Ω)
    (h : ∀ t : Time, threshold omega ≤ (t : Mass) →
        Y.process t omega = ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) * amplitude omega) :
    (∀ t : Time, threshold omega ≤ (t : Mass) → Y.process t omega ≤ amplitude omega) ∧
    (0 < c → amplitude omega < ⊤ → threshold omega < ⊤ →
      Tendsto (fun t : Time => Y.process t omega) atTop (nhds 0)) := by
  constructor
  · intro t ht
    rw [h t ht]
    have hmul : 0 ≤ (c : ℝ) * (t : ℝ) := mul_nonneg c.property t.property
    have hexp : Real.exp (-((c : ℝ) * (t : ℝ))) ≤ 1 :=
      (Real.exp_le_one_iff).mpr (neg_nonpos.mpr hmul)
    have h1 : ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) ≤ 1 := by
      have := ENNReal.ofReal_le_ofReal hexp
      simpa using this
    calc ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) * amplitude omega
        ≤ 1 * amplitude omega := ennreal_mul_mono_left h1 (amplitude omega)
      _ = amplitude omega := one_mul (amplitude omega)
  · intro hc hamp hthr
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hmul : Tendsto (fun x : ℝ => (c : ℝ) * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hcR).2 tendsto_id
    have hexpR : Tendsto (fun x : ℝ => Real.exp (-((c : ℝ) * x))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have htime : Tendsto (fun t : Time => Real.exp (-((c : ℝ) * (t : ℝ))))
        (atTop : Filter Time) (nhds 0) :=
      tendsto_atTop_of_tendsto_real hexpR
    have hmulR : Tendsto (fun t : Time =>
        Real.exp (-((c : ℝ) * (t : ℝ))) * (amplitude omega).toReal)
        (atTop : Filter Time) (nhds 0) := by
      simpa using htime.mul_const (amplitude omega).toReal
    have hcont : Tendsto ENNReal.ofReal (nhds 0) (nhds (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.tendsto 0
    have hof : Tendsto (ENNReal.ofReal ∘
        fun t : Time => Real.exp (-((c : ℝ) * (t : ℝ))) * (amplitude omega).toReal)
        (atTop : Filter Time) (nhds 0) := by
      have hcomp := Filter.Tendsto.comp hcont hmulR
      simpa only [ENNReal.ofReal_zero] using hcomp
    have hconv : (ENNReal.ofReal ∘
        fun t : Time => Real.exp (-((c : ℝ) * (t : ℝ))) * (amplitude omega).toReal) =
        (fun t : Time =>
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) * amplitude omega) := by
      funext t
      simp only [Function.comp_apply]
      have h1 : ENNReal.ofReal
          (Real.exp (-((c : ℝ) * (t : ℝ))) * (amplitude omega).toReal) =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) *
            ENNReal.ofReal ((amplitude omega).toReal) :=
        ENNReal.ofReal_mul (Real.exp_nonneg _)
      have h2 : ENNReal.ofReal ((amplitude omega).toReal) = amplitude omega :=
        ENNReal.ofReal_toReal (ne_of_lt hamp)
      rw [h1, h2]
    have hmult : Tendsto (fun t : Time =>
        ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) * amplitude omega)
        (atTop : Filter Time) (nhds 0) :=
      hof.congr' (Filter.EventuallyEq.of_eq hconv)
    have hev : (fun t : Time => Y.process t omega) =ᶠ[(atTop : Filter Time)]
        (fun t : Time =>
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) * amplitude omega) := by
      refine Filter.eventually_atTop.2 ⟨(threshold omega).toNNReal, ?_⟩
      intro t ht
      have htail : threshold omega ≤ (t : Mass) := by
        have h1 : ((threshold omega).toNNReal : Mass) ≤ (t : Mass) :=
          (ENNReal.coe_le_coe).mpr ht
        have h2 : ((threshold omega).toNNReal : Mass) = threshold omega := by
          rw [ENNReal.coe_toNNReal (ne_of_lt hthr)]
        rw [h2] at h1
        exact h1
      exact h t htail
    exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) hmult

end Kyprianou.Ch10.Round14.StreamB

/-- The sharp interface needed by Exercise 10.1(ii): the integer-time surrogate
of the conclusion event is measurable, and the exponential tail is bounded by its
amplitude and vanishes at infinity. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (c : Time)
    (amplitude threshold : Ω → Mass) :
    Measurable amplitude → Measurable threshold →
    MeasurableSet {omega | 0 < amplitude omega ∧ amplitude omega < ⊤ ∧ threshold omega < ⊤ ∧
      ∀ n : ℕ, threshold omega ≤ (n : Mass) →
        Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega} ∧
    ∀ (omega : Ω),
      (∀ t : Time, threshold omega ≤ (t : Mass) →
        Y.process t omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) * amplitude omega) →
      (∀ t : Time, threshold omega ≤ (t : Mass) → Y.process t omega ≤ amplitude omega) ∧
      (0 < c → amplitude omega < ⊤ → threshold omega < ⊤ →
        Tendsto (fun t : Time => Y.process t omega) atTop (nhds 0)) := by
  intro hamp hthr
  constructor
  · exact Kyprianou.Ch10.Round14.StreamB.measurable_eventual_exponential_at_integers
      Y c amplitude threshold hamp hthr
  · intro omega h
    exact Kyprianou.Ch10.Round14.StreamB.eventual_exponential_bounded_and_vanishes
      Y c amplitude threshold omega h
