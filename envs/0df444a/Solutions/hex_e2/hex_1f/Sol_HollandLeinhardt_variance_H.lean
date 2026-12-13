-- Prove2me | solution 1 for HollandLeinhardt.variance_H
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:39:30.90606+00:00
-- url     : https://prove2.me/submissions/1bae9eb9-04f3-4614-98a2-d703243710bb

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem
import Theorems.hex_47.hex_e1.Thm_HollandLeinhardt_card_pairsWith
import Theorems.hex_5c.hex_a9.Thm_HollandLeinhardt_pairsWith_self
import Theorems.hex_0d.hex_00.Thm_HollandLeinhardt_covariance_H_grouped
import Theorems.hex_74.hex_ae.Thm_HollandLeinhardt_choose_sq_eq

section
open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

omit hcls [MeasurableSpace Ω] in
lemma H_eq_sum (u : ι) :
    H k cls u = fun ω => ∑ K ∈ subsets V k, {ω | cls ω K = u}.indicator (1 : Ω → ℝ) ω := by
  classical
  ext ω
  simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]

lemma memLp_H [IsProbabilityMeasure μ] (u : ι) (p : ENNReal) : MemLp (H k cls u) p μ := by
  rw [H_eq_sum]
  exact memLp_finsetSum _ fun K _ => (memLp_const 1).indicator (hcls K u)

end Indicators

/-- Multiplying an average back by its denominator recovers the sum, also when there are no
terms (then the denominator and the sum both vanish). -/
lemma choose_mul_pbar (u : ι) :
    ((Fintype.card V).choose k : ℝ) * pbar μ k cls u = ∑ K ∈ subsets V k, P μ cls K u := by
  unfold pbar
  rcases eq_or_ne ((Fintype.card V).choose k : ℝ) 0 with h | h
  · have : subsets V k = ∅ := by
      rw [← card_eq_zero, card_powersetCard, card_univ]; exact_mod_cast h
    rw [this, sum_empty, h, zero_mul]
  · exact mul_div_cancel₀ _ h

lemma card_mul_pbarj (j : ℕ) (u v : ι) :
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
      pbarj μ k cls j u v = ∑ p ∈ pairsWith V k j, P2 μ cls p.1 p.2 u v := by
  unfold pbarj
  rcases eq_or_ne ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
    k.choose j : ℝ) 0 with h | h
  · have : pairsWith V k j = ∅ := by
      rw [← card_eq_zero, card_pairsWith]; exact_mod_cast h
    rw [this, sum_empty, h, zero_mul]
  · exact mul_div_cancel₀ _ h

/-- On the diagonal pairs (`j = k`), `p̄_k(u,u) = p̄(u)`. -/
lemma card_mul_pbarj_self_same (u : ι) :
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - k) * k.choose k : ℝ) *
      pbarj μ k cls k u u = (Fintype.card V).choose k * pbar μ k cls u := by
  rw [card_mul_pbarj, choose_mul_pbar, pairsWith_self, sum_map]
  refine sum_congr rfl fun K _ => ?_
  change μ.real {ω | cls ω K = u ∧ cls ω K = u} = μ.real {ω | cls ω K = u}
  simp only [and_self]

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
theorem solution [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    (u : ι) :
    Var[H k cls u; μ] = (Fintype.card V).choose k *
      (pbar μ k cls u * (1 - pbar μ k cls u) +
        ∑ j ∈ range k, ((Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
          (pbarj μ k cls j u u - pbar μ k cls u ^ 2)) := by
  rw [← covariance_self (memLp_H hcls u 2).aestronglyMeasurable.aemeasurable,
    covariance_H_grouped μ k cls hcls,
    show ∀ a b : ℝ, a * b * (a * b) = a * b ^ 2 * a from fun a b => by ring,
    choose_sq_eq, sum_range_succ, sum_range_succ, card_mul_pbarj_self_same]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
  rw [mul_add, mul_sum]
  have : ∀ j ∈ range k, ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
      k.choose j : ℝ) * pbarj μ k cls j u u - ((Fintype.card V).choose k *
        (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) * pbar μ k cls u ^ 2 =
      (Fintype.card V).choose k * (((Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
        (pbarj μ k cls j u u - pbar μ k cls u ^ 2)) := fun j _ => by ring
  rw [← sum_congr rfl this, sum_sub_distrib]
  ring
