-- Prove2me | solution 1 for MinModulusMission.minimum_cube_rigidity_iff_repeated_coin_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T00:14:17.289839+00:00
-- url     : https://prove2.me/submissions/030afe88-1e92-49fe-ba8a-23821d19d9c9

import Mathlib

namespace DoublingEscape
open Finset
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

def ind (S : Finset ι) (i : ι) : ℕ := if i ∈ S then 1 else 0

theorem sum_ind (S : Finset ι) : ∑ i, ind S i = S.card := by
  simp [ind]

theorem sum_ind_smul (S : Finset ι) (b : ι → G) :
    ∑ i, ind S i • b i = ∑ i ∈ S, b i := by
  simp [ind]

end DoublingEscape

/-! An exact repeated-coin test for minimum-weight rigidity of a proper cube.
This justifies a faster finite falsification search; it is not a modulus bound. -/
set_option autoImplicit false
open Finset DoublingEscape
namespace MinimumRigidityTest
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
variable (z : ι → G)

theorem full_minimum_iff_no_repeat
    (hcube : Function.Injective (fun S : Finset ι => ∑ i ∈ S, z i)) :
    (∀ k : ι → ℕ, (∑ i, k i) ≤ Fintype.card ι →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1) ↔
    ∀ (i : ι) (k : ι → ℕ), (∑ j, k j) + 2 ≤ Fintype.card ι →
      (∑ j, k j • z j) + 2 • z i ≠ ∑ j, z j := by
  classical
  constructor
  · intro hfull i k hk he
    let l := fun j => k j + 2 * ind {i} j
    have hw : (∑ j, l j) ≤ Fintype.card ι := by
      simpa [l, sum_add_distrib, ← mul_sum, sum_ind] using hk
    have hs : (∑ j, l j • z j) = ∑ j, z j := by
      simpa [l, add_smul, mul_smul, sum_add_distrib, ← smul_sum, sum_ind_smul]
        using he
    have hh := hfull l hw hs i
    simp [l, ind] at hh
  · intro htest k hk he
    have hsmall : ∀ i, k i ≤ 1 := by
      intro i
      by_contra hi
      have hi2 : 2 ≤ k i := by omega
      let l := fun j => if j = i then k j - 2 else k j
      have hdecomp : k = fun j => l j + 2 * ind {i} j := by
        funext j
        by_cases hj : j = i
        · subst j; simp [l, ind]; omega
        · simp [l, ind, hj]
      have hw : (∑ j, l j) + 2 ≤ Fintype.card ι := by
        rw [hdecomp] at hk
        simpa [sum_add_distrib, ← mul_sum, sum_ind] using hk
      have hs : (∑ j, l j • z j) + 2 • z i = ∑ j, z j := by
        rw [hdecomp] at he
        simpa [add_smul, mul_smul, sum_add_distrib, ← smul_sum, sum_ind_smul]
          using he
      exact htest i l hw hs
    let S := univ.filter (fun i => k i = 1)
    have hind : k = ind S := by
      funext i
      by_cases hi : k i = 1
      · simp [S, ind, hi]
      · have hi0 : k i = 0 := by have := hsmall i; omega
        simp [S, ind, hi0]
    have hsum : (∑ i ∈ S, z i) = ∑ i ∈ (univ : Finset ι), z i := by
      simpa [hind, sum_ind_smul] using he
    have hS := hcube hsum
    intro i
    rw [hind, hS]
    simp [ind]

end MinimumRigidityTest

theorem solution (G : Type*) [AddCommGroup G] (K : ℕ) (z : Fin K → G)
    (hcube : Function.Injective (fun S : Finset (Fin K) => ∑ i ∈ S, z i)) :
    (∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1) ↔
    ∀ (i : Fin K) (k : Fin K → ℕ), (∑ j, k j) + 2 ≤ K →
      (∑ j, k j • z j) + 2 • z i ≠ ∑ j, z j := by
  simpa only [Fintype.card_fin] using
    MinimumRigidityTest.full_minimum_iff_no_repeat z hcube

#print axioms solution
