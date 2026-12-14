-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.Supplement.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:33:01.134219+00:00
-- url     : https://prove2.me/submissions/fe35a574-d342-41dd-b47f-494e56222109

import Mathlib
import Definitions.hex_19.hex_8d.Def_ExplicitTensorBarrier694_Explicit_Supplement_OddWitness

open scoped BigOperators
open Polynomial

open ExplicitTensorBarrier694.Explicit.Supplement

namespace P2M_f25ce349

lemma delta_insert (i : ℕ) (T : Finset ℕ) (hi : i ∉ T) :
    vandermondeDelta (insert i T) = vandermondeDelta T *
      ((∏ b ∈ T.filter (fun b => i < b), ((b:ℂ) - (i:ℂ))) *
        ∏ a ∈ T.filter (fun a => a < i), ((i:ℂ) - (a:ℂ))) := by
  unfold vandermondeDelta
  rw [Finset.prod_insert hi]
  have h1 : (insert i T).filter (fun j => i < j) = T.filter (fun j => i < j) := by
    rw [Finset.filter_insert]; simp
  rw [h1]
  have h2 : ∀ a ∈ T, ∏ j ∈ (insert i T).filter (fun j => a < j), ((j:ℂ) - (a:ℂ)) =
      (if a < i then ((i:ℂ) - (a:ℂ)) else 1) *
        ∏ j ∈ T.filter (fun j => a < j), ((j:ℂ) - (a:ℂ)) := by
    intro a ha
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.prod_insert]
      simp [hi]
    · simp
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, ← Finset.prod_filter]
  ring

lemma delta_sq_insert (i : ℕ) (T : Finset ℕ) (hi : i ∉ T) :
    vandermondeDelta (insert i T) ^ 2 =
      vandermondeDelta T ^ 2 * (∏ b ∈ T, ((i:ℂ) - (b:ℂ))) ^ 2 := by
  rw [delta_insert i T hi, mul_pow]
  congr 1
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun b => i < b)]
  congr 1
  · apply Finset.prod_congr rfl; intro b _; ring
  · have : T.filter (fun b => ¬ i < b) = T.filter (fun a => a < i) := by
      apply Finset.filter_congr
      intro b hb
      have : b ≠ i := fun h => hi (h ▸ hb)
      omega
    rw [this]

end P2M_f25ce349

open P2M_f25ce349

theorem solution (p : ℕ) (hp : 1 ≤ p) (f : ℂ[X])
    (hf : f ∈ Polynomial.degreeLT ℂ (2 * p + 1))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * p + 1)) (hcard : S.card = p + 1)
    (hvan : ∀ i ∈ S, f.eval (i : ℂ) = 0) :
    ∑ i ∈ S, vandermondeDelta (S.erase i) ^ 2 * (derivative f).eval (i : ℂ) = 0 := by
  classical
  have hinj : Set.InjOn (Nat.cast : ℕ → ℂ) S := by
    intro a _ b _ hab
    exact_mod_cast hab
  have hNmonic : (Lagrange.nodal S (Nat.cast : ℕ → ℂ)).Monic := Lagrange.nodal_monic
  have hNdeg : (Lagrange.nodal S (Nat.cast : ℕ → ℂ)).natDegree = p + 1 := by
    rw [Lagrange.natDegree_nodal, hcard]
  have hmod : f %ₘ (Lagrange.nodal S (Nat.cast : ℕ → ℂ)) = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero S hinj
    · calc (f %ₘ (Lagrange.nodal S (Nat.cast : ℕ → ℂ))).degree
            < (Lagrange.nodal S (Nat.cast : ℕ → ℂ)).degree :=
              Polynomial.degree_modByMonic_lt f hNmonic
        _ = S.card := Lagrange.degree_nodal
    · intro i hi
      have h := Polynomial.modByMonic_add_div f (Lagrange.nodal S (Nat.cast : ℕ → ℂ))
      have h' : (f %ₘ (Lagrange.nodal S (Nat.cast : ℕ → ℂ))).eval (i : ℂ) +
          ((Lagrange.nodal S (Nat.cast : ℕ → ℂ)) *
            (f /ₘ (Lagrange.nodal S (Nat.cast : ℕ → ℂ)))).eval (i : ℂ) = f.eval (i : ℂ) := by
        rw [← eval_add, h]
      rw [eval_mul, Lagrange.eval_nodal_at_node hi, hvan i hi] at h'
      simpa using h'
  set g := f /ₘ (Lagrange.nodal S (Nat.cast : ℕ → ℂ)) with hg
  have hfN : f = (Lagrange.nodal S (Nat.cast : ℕ → ℂ)) * g := by
    have h := Polynomial.modByMonic_add_div f (Lagrange.nodal S (Nat.cast : ℕ → ℂ))
    rw [hmod, zero_add] at h
    exact h.symm
  have hfdeg : f.natDegree ≤ 2 * p := by
    rw [Polynomial.mem_degreeLT] at hf
    by_cases hf0 : f = 0
    · rw [hf0]; simp
    · have := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf
      omega
  have hgdeg : g.degree < p := by
    have hgn : g.natDegree = f.natDegree - (p + 1) := by
      rw [hg, Polynomial.natDegree_divByMonic f hNmonic, hNdeg]
    have hlt : g.natDegree < p := by omega
    calc g.degree ≤ g.natDegree := Polynomial.degree_le_natDegree
      _ < p := by exact_mod_cast hlt
  have hderiv : ∀ i ∈ S, (derivative f).eval (i : ℂ) =
      g.eval (i : ℂ) * ∏ j ∈ S.erase i, ((i : ℂ) - (j : ℂ)) := by
    intro i hi
    rw [hfN, derivative_mul, eval_add, eval_mul, eval_mul]
    have h1 : (Lagrange.nodal S (Nat.cast : ℕ → ℂ)).eval (i : ℂ) = 0 :=
      Lagrange.eval_nodal_at_node hi
    have h2 : (derivative (Lagrange.nodal S (Nat.cast : ℕ → ℂ))).eval (i : ℂ) =
        ∏ j ∈ S.erase i, ((i : ℂ) - (j : ℂ)) := by
      rw [Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal]
    rw [h1, h2]; ring
  have hcoeff := Lagrange.coeff_eq_sum hinj (P := g) (by rw [hcard]; exact lt_of_lt_of_le hgdeg (by exact_mod_cast Nat.le_succ p))
  have hcoeff0 : g.coeff (S.card - 1) = 0 := by
    rw [hcard, Nat.add_sub_cancel]
    exact Polynomial.coeff_eq_zero_of_degree_lt hgdeg
  have hP : ∀ i ∈ S, ∏ j ∈ S.erase i, ((i : ℂ) - (j : ℂ)) ≠ 0 := by
    intro i hi
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    intro h
    apply hji
    have : (i : ℂ) = (j : ℂ) := sub_eq_zero.mp h
    exact_mod_cast this.symm
  have hdelta : ∀ i ∈ S, vandermondeDelta S ^ 2 =
      vandermondeDelta (S.erase i) ^ 2 * (∏ j ∈ S.erase i, ((i : ℂ) - (j : ℂ))) ^ 2 := by
    intro i hi
    have := delta_sq_insert i (S.erase i) (Finset.notMem_erase i S)
    rwa [Finset.insert_erase hi] at this
  calc ∑ i ∈ S, vandermondeDelta (S.erase i) ^ 2 * (derivative f).eval (i : ℂ)
      = ∑ i ∈ S, vandermondeDelta S ^ 2 *
          (g.eval (i : ℂ) / ∏ j ∈ S.erase i, ((i : ℂ) - (j : ℂ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hderiv i hi, hdelta i hi]
        field_simp [hP i hi]
    _ = vandermondeDelta S ^ 2 * g.coeff (S.card - 1) := by
        rw [hcoeff, Finset.mul_sum]
    _ = 0 := by rw [hcoeff0, mul_zero]
