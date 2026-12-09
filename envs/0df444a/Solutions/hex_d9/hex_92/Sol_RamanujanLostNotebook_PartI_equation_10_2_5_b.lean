-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_2_5_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T22:39:48.687834+00:00
-- url     : https://prove2.me/submissions/ff197bdd-cbca-42fd-b731-1765fe45515b

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_2_5_b`

Title: Signed numerator series as a bilateral theta series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ (k + 1) *
      q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1))) ∧
    1 + (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
      q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1))) =
      ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) := by
  let f : ℤ → ℂ := RNotes.ramanujanThetaTerm (-(q^2)) (-(q^3))
  have hab : ‖(-(q^2)) * (-(q^3))‖ < 1 := by
    rw [show (-(q^2)) * (-(q^3)) = q^5 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs : Summable f :=
    RNotes.thetaSummable_of_norm_mul_lt_one _ _ hab
  have hp : Summable (fun k : ℕ => f ((k : ℤ)+1)) :=
    hs.comp_injective (fun x y h => by omega)
  have hn : Summable (fun k : ℕ => f (-((k : ℤ)+1))) :=
    hs.comp_injective (fun x y h => by omega)
  have hpair (k : ℕ) :
      f ((k : ℤ)+1) + f (-((k : ℤ)+1)) =
        (-1 : ℂ)^(k+1) * q^((k+1)*(5*(k+1)-1)/2) *
          (1+q^(k+1)) := by
    let m : ℕ := k+1
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hcast : (m : ℤ) = (k : ℤ)+1 := by simp [m]
    rw [← hcast]
    change RNotes.ramanujanThetaTerm (-(q^2)) (-(q^3)) (m : ℤ) +
      RNotes.ramanujanThetaTerm (-(q^2)) (-(q^3)) (-(m : ℤ)) = _
    rw [RNotes.ramanujanThetaTerm_natCast,
      RNotes.ramanujanThetaTerm_neg_natCast]
    have hprod : (-(q^2)) * (-(q^3)) = q^5 := by ring
    have h2 : (-(q^2))^m = (-1 : ℂ)^m * q^(2*m) := by
      rw [show -(q^2) = (-1 : ℂ) * q^2 by ring, mul_pow, pow_mul]
    have h3 : (-(q^3))^m = (-1 : ℂ)^m * q^(3*m) := by
      rw [show -(q^3) = (-1 : ℂ) * q^3 by ring, mul_pow, pow_mul]
    have h5 : (q^5)^(Nat.choose m 2) = q^(5*Nat.choose m 2) :=
      (pow_mul q 5 (Nat.choose m 2)).symm
    simp only [RNotes.thetaNatTerm, hprod, h2, h3, h5]
    have hc : 2 * Nat.choose m 2 = m*(m-1) := by
      rw [Nat.choose_two_right]
      have hd : 2 ∣ m*(m-1) := by
        have hi := Int.two_dvd_mul_add_one ((m : ℤ)-1)
        have hj : (2 : ℤ) ∣ (m : ℤ)*((m : ℤ)-1) := by
          convert hi using 1 <;> ring
        exact_mod_cast (show (2 : ℤ) ∣ ((m*(m-1) : ℕ) : ℤ) by
          simpa only [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] using hj)
      omega
    have hsub : m*(5*m-1) = 4*m+5*(m*(m-1)) := by
      change (k+1)*(5*(k+1)-1) = 4*(k+1)+5*((k+1)*((k+1)-1))
      rw [show 5*(k+1)-1 = 5*k+4 by omega, Nat.add_sub_cancel]
      ring
    have hex : m*(5*m-1)/2 = 2*m+5*Nat.choose m 2 := by omega
    change (-1 : ℂ)^m * q^(2*m) * q^(5*Nat.choose m 2) +
      (-1 : ℂ)^m * q^(3*m) * q^(5*Nat.choose m 2) =
      (-1 : ℂ)^m * q^(m*(5*m-1)/2) * (1+q^m)
    rw [hex, pow_add, show 3*m = 2*m+m by omega, pow_add]
    ring
  have hsum := (hp.add hn).congr hpair
  refine ⟨hsum, ?_⟩
  change _ = ∑' n : ℤ, f n
  have hzero : f 0 = 1 := by
    norm_num [f, RNotes.ramanujanThetaTerm, RNotes.thetaForwardExponent,
      RNotes.thetaBackwardExponent]
  calc
    _ = 1 + (∑' k : ℕ, (f ((k : ℤ)+1) + f (-((k : ℤ)+1)))) := by
      exact congrArg (fun z : ℂ => 1+z) (tsum_congr (fun k => (hpair k).symm))
    _ = 1 + ((∑' k : ℕ, f ((k : ℤ)+1)) +
        (∑' k : ℕ, f (-((k : ℤ)+1)))) := by rw [hp.tsum_add hn]
    _ = _ := by
      rw [tsum_of_add_one_of_neg_add_one hp hn, hzero]
      ring
