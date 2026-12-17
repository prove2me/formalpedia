-- Prove2me | solution 1 for Sublemma.MO.mo_103196
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:13.853224+00:00
-- url     : https://prove2.me/submissions/4c75fac9-1f9b-4b8a-b6a9-9f4d5942b8b5

import Mathlib
import Definitions.hex_69.hex_17.Def_Sublemma_Rem_mo_103196

set_option autoImplicit false

open Problem
open Polynomial

namespace OMA.P_mo_103196

open Polynomial Problem

theorem two_eq : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem support_sum (s : Finset ℕ) : (∑ i ∈ s, (X : (ZMod 2)[X]) ^ i).support = s := by
  ext n
  rw [mem_support_iff, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h <;> simp [h]

theorem weight_sum (s : Finset ℕ) : weight (∑ i ∈ s, (X : (ZMod 2)[X]) ^ i) = s.card := by
  rw [weight, support_sum]

theorem fp_eq (N : ℕ) (hN : 6 ≤ N) :
    f N * (X + 1) = ∑ i ∈ ({N + 1, N, 4, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton, f]
  linear_combination (X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * two_eq

theorem gp_eq (N : ℕ) (hN : 6 ≤ N) :
    g N * (X + 1) = ∑ i ∈ ({N + 1, N, 5, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton, g]
  linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * two_eq

theorem f_eq (N : ℕ) (hN : 6 ≤ N) :
    f N = ∑ i ∈ ({N, 3, 2, 1, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, f]
  ring

theorem g_eq (N : ℕ) (hN : 6 ≤ N) :
    g N = ∑ i ∈ ({N, 4, 3, 2, 1, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, g]
  ring

end OMA.P_mo_103196

open Polynomial in
theorem solution : ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N) := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun q : (ZMod 2)[X] => q.coeff 1) h
    simp [coeff_one] at this
  · rw [OMA.P_mo_103196.fp_eq N hN, OMA.P_mo_103196.gp_eq N hN,
      OMA.P_mo_103196.f_eq N hN, OMA.P_mo_103196.g_eq N hN,
      OMA.P_mo_103196.weight_sum, OMA.P_mo_103196.weight_sum,
      OMA.P_mo_103196.weight_sum, OMA.P_mo_103196.weight_sum]
    have c1 : ({N + 1, N, 4, 0} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega)]
      simp
    have c2 : ({N + 1, N, 5, 0} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega)]
      simp
    have c3 : ({N, 3, 2, 1, 0} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp <;> omega)]
      simp
    have c4 : ({N, 4, 3, 2, 1, 0} : Finset ℕ).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp <;> omega)]
      simp
    rw [c1, c2, c3, c4]
    norm_num
