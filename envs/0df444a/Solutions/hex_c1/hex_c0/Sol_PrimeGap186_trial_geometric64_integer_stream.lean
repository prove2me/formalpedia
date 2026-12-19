-- Prove2me | solution 1 for PrimeGap186.trial_geometric64_integer_stream
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:45:34.684206+00:00
-- url     : https://prove2.me/submissions/86955ed0-a1d0-476b-ab6d-0ffd48d4ef11

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_97.hex_13.Thm_PrimeGap186_trial_rational_cell_floor
import Theorems.hex_d7.hex_73.Thm_PrimeGap186_trial_integer_difference_stream
open MeasureTheory Set PrimeGap186
open Polynomial
namespace PrimeGap186.Stream
lemma scaled (q : ℚ) (D : ℕ) (h : q.den ∣ D) :
    ((⌊(D:ℚ)*q⌋:ℤ):ℚ) = D*q := by
  obtain ⟨b,rfl⟩ := h
  have E : ((q.den*b : ℕ):ℚ)*q = ((q.num*(b:ℤ):ℤ):ℚ) := by
    rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
  rw [E,Int.floor_intCast]
end PrimeGap186.Stream
set_option maxHeartbeats 1800000 in
theorem solution (k b : ℕ) :
    let I := fun p : ℚ[X] => ∑ i ∈ p.support,
      monomial (i+1) (p.coeff i / ((i:ℚ)+1))
    let J := fun (p : ℚ[X]) (a : ℚ) => I p - C ((I p).eval a)
    let w := (2*(k:ℚ))⁻¹
    let r := (∑ i ∈ Finset.range 64, (1-X*C w)^i) * C w
    let p := J r k
    let q := J (p.comp (X-C (k:ℚ)) * r) (2*k)
    let F := I (1 - p + if 2*k ≤ b then q else 0)
    let d := if 2*k ≤ b then 129 else 65
    let u := fun i : ℕ => (2:ℚ)^64 * F.eval ((b:ℚ)+i)
    let D := (Finset.range (d+1)).lcm (fun i => (u i).den)
    let y := fun i => ⌊(D:ℚ) * u i⌋
    let v := fun i : ℕ => if i < d then (fwdDiff (1:ℕ))^[i+1] y 0 else (0:ℤ)
    let step := fun z : ℕ → ℤ => fun i => if i < d then z i + z (i+1) else 0
    ∀ j : ℕ, (2*k ≤ b+j ↔ 2*k ≤ b) →
      let R := fun t : ℝ => (∑ i ∈ Finset.range 64, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
      let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
      let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
      let a := ∫ x in ((b+j:ℕ):ℝ)..((b+j:ℕ):ℝ)+1,
        1 - P x + if 2*k ≤ b+j then Q x else 0
      ⌊(2:ℝ)^64 * a⌋ = (step^[j] v) 0 / (D:ℤ) := by
  intro I J w r p q F d u D y v step j hj R P Q a
  have hi (g : ℚ[X]) : (I g).natDegree ≤ g.natDegree + 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i h
    exact (natDegree_monomial_le _).trans
      (Nat.add_le_add_right (le_natDegree_of_ne_zero (mem_support_iff.mp h)) 1)
  have hJ (g : ℚ[X]) (x : ℚ) : (J g x).natDegree ≤ g.natDegree + 1 :=
    (natDegree_sub_le _ _).trans (max_le (hi g) (by simp))
  have hr : r.natDegree ≤ 63 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    apply natDegree_sum_le_of_forall_le
    intro i h
    rw [natDegree_pow]
    have h1 : (1-X*C w).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact (Nat.mul_le_mul_left i h1).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp h))
  have hp : p.natDegree ≤ 64 := (hJ r _).trans (Nat.add_le_add_right hr 1)
  have hq : q.natDegree ≤ 128 := by
    apply (hJ _ _).trans
    apply Nat.add_le_add_right
    apply natDegree_mul_le.trans
    rw [natDegree_comp]
    have h1 : (X-C (k:ℚ)).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact Nat.add_le_add (Nat.mul_le_mul hp h1) hr
  have hd : F.natDegree ≤ d := by
    have hl : (1-p).natDegree ≤ 64 := (natDegree_sub_le _ _).trans (max_le (by simp) hp)
    apply (hi _).trans
    unfold d
    split
    · exact Nat.add_le_add_right ((natDegree_add_le _ _).trans (max_le (by omega) hq)) 1
    · simpa using Nat.add_le_add_right hl 1
  have hD : 0 < D := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (u i).den_nz)
  have hy (i : ℕ) (h : i ≤ d) : (y i : ℚ) = D * (2:ℚ)^64 * F.eval ((b:ℚ)+i) := by
    rw [mul_assoc]
    exact PrimeGap186.Stream.scaled (u i) D (Finset.dvd_lcm (Finset.mem_range.mpr (by omega)))
  have E := trial_integer_difference_stream F b d D 64 y hd hD hy j
  have A := trial_rational_cell_floor k (b+j) 64
  dsimp only at A
  conv_rhs at A => simp only [hj,Nat.cast_add]
  refine Eq.trans ?_ E.symm
  dsimp only [F,I,J,w,r,p,q,a,P,Q,R]
  exact A
