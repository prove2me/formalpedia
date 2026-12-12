-- Prove2me | solution 1 for SymBoolFunc.exists_arc_point_large
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:53.55445+00:00
-- url     : https://prove2.me/submissions/41fe0e50-348e-4bbf-9f47-d71a1c87fef5

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

section

theorem Multiset.norm_prod_map {α β : Type*} [SeminormedCommRing α] [NormOneClass α] [NormMulClass α] (s : Multiset β) (f : β → α) :
    ‖(s.map f).prod‖ = (s.map (‖f ·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

/-- Jensen's inequality for a polynomial: `log |A(0)| ≤ log 𝓜(A)`. -/
theorem log_norm_eval_zero_le_logMahlerMeasure (A : ℂ[X]) (hA : A.eval 0 ≠ 0) :
    Real.log ‖A.eval 0‖ ≤ A.logMahlerMeasure := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
  have hsplit : A.eval 0 = A.leadingCoeff * (A.roots.map fun a ↦ -a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits A).eq_prod_roots]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have hroot0 : ∀ a ∈ A.roots, a ≠ 0 := by
    intro a ha h; apply hA
    have := (mem_roots hA0).mp ha; rw [h] at this; exact this
  rw [hsplit, norm_mul, Real.log_mul (by simpa using hA0) (by
    rw [Multiset.norm_prod_map]; apply Multiset.prod_ne_zero; simp only [Multiset.mem_map,
    not_exists, not_and]; intro a ha h; exact hroot0 a ha (by simpa using h)),
    Multiset.norm_prod_map, Real.log_multiset_prod (by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      rw [norm_neg]; exact norm_ne_zero_iff.mpr (hroot0 a ha))]
  gcongr
  rw [Multiset.map_map]
  apply Multiset.sum_map_le_sum_map
  intro a _
  simp only [Function.comp, norm_neg, Real.posLog]; exact le_max_right _ _

theorem countable_circle_zeros (A : ℂ[X]) (hA : A ≠ 0) :
    {θ : ℝ | A.eval (circleMap 0 1 θ) = 0}.Countable := by
  classical
  have hsub : {θ : ℝ | A.eval (circleMap 0 1 θ) = 0} ⊆
      ⋃ a ∈ A.roots.toFinset, {θ : ℝ | circleMap 0 1 θ = a} := by
    intro θ hθ
    simp only [Set.mem_iUnion, Multiset.mem_toFinset]
    exact ⟨_, (mem_roots hA).mpr hθ, rfl⟩
  refine Set.Countable.mono hsub ((A.roots.toFinset.countable_toSet).biUnion fun a _ ↦ ?_)
  by_cases hne : {θ : ℝ | circleMap 0 1 θ = a}.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hne
    have : {θ : ℝ | circleMap 0 1 θ = a} ⊆ Set.range fun n : ℤ ↦ θ₀ + n * (2 * π) := by
      intro θ hθ
      have h1 : Complex.exp (θ * Complex.I) = Complex.exp (θ₀ * Complex.I) := by
        have := hθ.trans (Eq.symm hθ₀); simpa [circleMap] using this
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
      refine ⟨n, ?_⟩
      have : ((θ : ℝ) : ℂ) = θ₀ + n * (2 * π) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hn]; ring
      exact_mod_cast this.symm
    exact (Set.countable_range _).mono this
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.countable_empty

theorem exists_arc_point_large__sol (A : ℂ[X]) (hA0 : 1 ≤ ‖A.eval 0‖) {h : ℝ} (hh : 0 < h)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ Real.exp h) {s : ℝ} (hs : 0 < s) (hsπ : s ≤ π) :
    ∃ θ : ℝ, |θ| ≤ s ∧ Real.exp (-(π * h / s)) ≤ ‖A.eval (circleMap 0 1 θ)‖ := by
  by_contra hcon
  push Not at hcon
  have hAne : A ≠ 0 := by rintro rfl; simp at hA0; linarith
  have hev0 : A.eval 0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hA0; norm_num at hA0
  set f : ℝ → ℝ := fun θ ↦ Real.log ‖A.eval (circleMap 0 1 θ)‖ with hf
  have hper : Function.Periodic f (2 * π) := fun θ ↦ by simp [hf, periodic_circleMap 0 1 θ]
  have hint0 : IntervalIntegrable f volume 0 (0 + 2 * π) := by
    have hm : MeromorphicOn (fun z ↦ A.eval z) (Metric.sphere (0 : ℂ) |1|) :=
      fun z _ ↦ (A.differentiable.analyticAt z).meromorphicAt
    have := hm.circleIntegrable_log_norm
    simpa [CircleIntegrable, zero_add] using this
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hper.intervalIntegrable (by positivity) hint0 a b
  -- Jensen
  have hJ : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, f θ := by
    have h1 := log_norm_eval_zero_le_logMahlerMeasure A hev0
    have h2 : 0 ≤ Real.log ‖A.eval 0‖ := Real.log_nonneg hA0
    rw [logMahlerMeasure, circleAverage_def, smul_eq_mul] at h1
    have h3 : 0 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ := h2.trans h1
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h3
  -- shift to `[-π, π]`
  have hshift : ∫ θ in (0 : ℝ)..2 * π, f θ = ∫ θ in (-π)..π, f θ := by
    have := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at this
    exact this
  -- bounds on the three pieces
  have hfle : ∀ θ, f θ ≤ h := by
    intro θ
    simp only [hf]
    by_cases h0 : A.eval (circleMap 0 1 θ) = 0
    · rw [h0, norm_zero, Real.log_zero]; exact hh.le
    · calc Real.log ‖A.eval (circleMap 0 1 θ)‖ ≤ Real.log (Real.exp h) :=
            Real.log_le_log (norm_pos_iff.mpr h0) (hT _ (by simp))
        _ = h := Real.log_exp h
  have hleft : ∫ θ in (-π)..(-s), f θ ≤ h * (π - s) := by
    have := intervalIntegral.integral_mono_on (a := -π) (b := -s) (by linarith) (hint _ _)
      (intervalIntegrable_const (c := h)) (fun θ _ ↦ hfle θ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  have hright : ∫ θ in s..π, f θ ≤ h * (π - s) := by
    have := intervalIntegral.integral_mono_on (a := s) (b := π) (by linarith) (hint _ _)
      (intervalIntegrable_const (c := h)) (fun θ _ ↦ hfle θ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  have hmid : ∫ θ in (-s)..s, f θ ≤ -(π * h / s) * (2 * s) := by
    have hnull : volume {θ : ℝ | A.eval (circleMap 0 1 θ) = 0} = 0 :=
      (countable_circle_zeros A hAne).measure_zero _
    have hae : f ≤ᵐ[volume.restrict (Set.Icc (-s) s)] fun _ ↦ -(π * h / s) := by
      have hZ : ∀ᵐ θ ∂volume, θ ∉ {θ : ℝ | A.eval (circleMap 0 1 θ) = 0} :=
        measure_eq_zero_iff_ae_notMem.mp hnull
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hZ] with θ hθ hmem
      have hne : A.eval (circleMap 0 1 θ) ≠ 0 := hθ
      have hlt := hcon θ (abs_le.mpr ⟨hmem.1, hmem.2⟩)
      have := Real.log_lt_log (norm_pos_iff.mpr hne) hlt
      rw [Real.log_exp] at this
      exact this.le
    have := intervalIntegral.integral_mono_ae_restrict (a := -s) (b := s) (by linarith) (hint _ _)
      (intervalIntegrable_const (c := -(π * h / s))) hae
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  have hsplit : ∫ θ in (-π)..π, f θ =
      (∫ θ in (-π)..(-s), f θ) + (∫ θ in (-s)..s, f θ) + ∫ θ in s..π, f θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hneg : ∫ θ in (-π)..π, f θ < 0 := by
    rw [hsplit]
    have : -(π * h / s) * (2 * s) = -(2 * π * h) := by field_simp
    nlinarith
  linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.exists_arc_point_large__sol := @SymBoolFunc.exists_arc_point_large__sol
