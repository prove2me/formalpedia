-- Prove2me | solution 1 for GlobalTheory.padicAlgCl_embedding_bounded_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T23:28:13.801855+00:00
-- url     : https://prove2.me/submissions/b0c76fd0-e378-4af7-bf64-6a9bf752108d

import Mathlib
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GlobalTheory
open Polynomial in
private lemma norm_le_one_of_monic_root_lemma {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : K[X]} (hp : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {x : K} (hx : p.eval x = 0) :
    ‖x‖ ≤ 1 := by
  by_contra h
  push_neg at h
  rw [hp.as_sum] at hx
  simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C] at hx
  set n := p.natDegree
  have hxn : x ^ n = -∑ i ∈ Finset.range n, p.coeff i * x ^ i := eq_neg_of_add_eq_zero_left hx
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn] at hxn
    simp at hxn
  have hle : ‖x ^ n‖ ≤ ‖x‖ ^ (n - 1) := by
    rw [hxn, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    calc ‖p.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) := by
          gcongr
          · exact hc i
          · exact h.le
      _ = ‖x‖ ^ (n - 1) := one_mul _
  rw [norm_pow] at hle
  have hlt : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ h (by omega)
  linarith
end GlobalTheory
end

set_option autoImplicit false
open GlobalTheory
open Polynomial
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    [TopologicalSpace O] [IsTopologicalRing O] (hO : IsAdic (IsLocalRing.maximalIdeal O))
    (ι : O →+* PadicAlgCl l)
    (hι : ∀ z : ℤ_[l], ι (algebraMap ℤ_[l] O z) = algebraMap ℚ_[l] (PadicAlgCl l) (z : ℚ_[l])) :
    (∀ a, ‖ι a‖ ≤ 1) ∧ (∀ a ∈ IsLocalRing.maximalIdeal O, ‖ι a‖ < 1) ∧ Continuous ι := by
  set g : ℤ_[l] →+* PadicAlgCl l := (algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom
  have hg : ι.comp (algebraMap ℤ_[l] O) = g := by
    ext z
    exact hι z
  have h1 : ∀ a, ‖ι a‖ ≤ 1 := by
    intro a
    obtain ⟨p, hpm, hpa⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[l]) a
    have hroot : (p.map g).eval (ι a) = 0 := by
      rw [eval_map, ← hg, ← hom_eval₂]
      rw [hpa, map_zero]
    refine norm_le_one_of_monic_root_lemma (hpm.map g) (fun i => ?_) hroot
    rw [coeff_map]
    change ‖algebraMap ℚ_[l] (PadicAlgCl l) ((p.coeff i : ℤ_[l]) : ℚ_[l])‖ ≤ 1
    rw [PadicAlgCl.norm_extends]
    exact PadicInt.norm_le_one _
  have hunit : ∀ u : Oˣ, ‖ι u‖ = 1 := by
    intro u
    have hprod : ‖ι u‖ * ‖ι ↑u⁻¹‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    have ha := h1 u
    have hb := h1 ↑u⁻¹
    have ha0 := norm_nonneg (ι u)
    have hb0 := norm_nonneg (ι ↑u⁻¹)
    nlinarith
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖlt : ‖ι ϖ‖ < 1 := by
    refine lt_of_le_of_ne (h1 ϖ) fun heq => ?_
    set x := algebraMap ℤ_[l] O (l : ℤ_[l])
    have hx : ‖ι x‖ = ‖(l : ℚ_[l])‖ := by
      rw [hι, PadicAlgCl.norm_extends]
      push_cast
      rfl
    have hlt : ‖ι x‖ < 1 := hx ▸ Padic.norm_p_lt_one
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero] at hx
      have : (0 : ℝ) < ‖(l : ℚ_[l])‖ := by
        rw [Padic.norm_p]
        have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
        positivity
      linarith
    obtain ⟨n, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    rw [hxu, map_mul, norm_mul, map_pow, norm_pow, heq, one_pow, mul_one, hunit] at hlt
    exact lt_irrefl _ hlt
  have hpow : ∀ n : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal O ^ n, ‖ι a‖ ≤ ‖ι ϖ‖ ^ n := by
    intro n a ha
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, norm_mul, map_pow, norm_pow]
    calc ‖ι b‖ * ‖ι ϖ‖ ^ n ≤ 1 * ‖ι ϖ‖ ^ n := by gcongr; exact h1 b
      _ = ‖ι ϖ‖ ^ n := one_mul _
  refine ⟨h1, fun a ha => ?_, ?_⟩
  · have := hpow 1 a (by rwa [pow_one])
    rw [pow_one] at this
    exact this.trans_lt hϖlt
  · refine continuous_of_continuousAt_zero ι ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hϖlt
    have hopen := (isAdic_iff.mp hO).1 n
    filter_upwards [hopen.mem_nhds (Ideal.zero_mem _)] with a ha
    rw [dist_zero_right]
    exact (hpow n a ha).trans_lt hn
end _root_.GlobalTheory
end GlobalTheory
