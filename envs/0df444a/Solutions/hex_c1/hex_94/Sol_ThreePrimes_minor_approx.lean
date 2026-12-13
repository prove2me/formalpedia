-- Prove2me | solution 1 for ThreePrimes.minor_approx
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:30.312385+00:00
-- url     : https://prove2.me/submissions/407e8d0e-2b19-41b7-8708-ec24383ecd79

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs

section
open Finset

namespace ElliottHalberstam

theorem distInt_le_abs_sub_intCast (x : ℝ) (z : ℤ) : distInt x ≤ |x - z| := round_le x z

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

section
open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

theorem mem_arcIdx {P : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ arcIdx P ↔ 1 ≤ x.1 ∧ x.1 ≤ P ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  simp [arcIdx, and_assoc]

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes
theorem solution {M N L P j : ℕ} (hj : j ∈ minor M N L P) (hL : 1 ≤ L) (hLN : L ≤ N) :
    ∃ a : ℤ, ∃ q : ℕ, P < q ∧ q * L ≤ N ∧ IsCoprime a q ∧
      |(j : ℝ) / M - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
  set Q := N / L
  have hQ : 0 < Q := Nat.div_pos hLN (by omega)
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ((j : ℝ) / M) hQ
  have hd0 : 0 < r.den := r.den_pos
  have hd0' : (0 : ℝ) < r.den := by exact_mod_cast hd0
  have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hrcast : ((r : ℚ) : ℝ) = (r.num : ℝ) / r.den := by
    rw [Rat.cast_def]
  have hcop : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
  by_cases hdP : r.den ≤ P
  · exfalso
    set b := r.num % (r.den : ℤ)
    have hb0 : 0 ≤ b := Int.emod_nonneg _ (by exact_mod_cast hd0.ne')
    have hblt : b < r.den := Int.emod_lt_of_pos _ (by exact_mod_cast hd0)
    have hbdef : b = r.num + r.den * (-(r.num / r.den)) := by
      simp only [b]; rw [Int.emod_def]; ring
    have hbcop : IsCoprime b (r.den : ℤ) := by
      rw [hbdef]; exact hcop.add_mul_left_left _
    have hbnat : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
    have hmem : (⟨r.den, b.toNat⟩ : Σ _ : ℕ, ℕ) ∈ arcIdx P := by
      rw [mem_arcIdx]
      refine ⟨hd0, hdP, ?_, ?_⟩
      · show b.toNat < r.den; omega
      · show Nat.Coprime b.toNat r.den
        rw [← Nat.isCoprime_iff_coprime, hbnat]; exact hbcop
    have hjmem : j ∈ arc M N L ⟨r.den, b.toNat⟩ := by
      simp only [arc, mem_filter]
      refine ⟨(mem_filter.1 hj).1, ?_⟩
      have hbr : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hbnat
      rw [hbr]
      have hnum : (r.num : ℝ) = b + r.den * ((r.num / r.den : ℤ) : ℝ) := by
        have := Int.emod_add_mul_ediv r.num r.den
        have : (r.num : ℝ) = ((b + r.den * (r.num / r.den) : ℤ) : ℝ) := by
          rw [this]
        rw [this]; push_cast; ring
      calc distInt ((j : ℝ) / M - b / r.den)
          ≤ |(j : ℝ) / M - b / r.den - ((r.num / r.den : ℤ) : ℝ)| :=
            distInt_le_abs_sub_intCast _ _
        _ = |(j : ℝ) / M - r| := by
            rw [hrcast, hnum]; congr 1; field_simp; ring
        _ ≤ 1 / ((Q + 1) * r.den) := hr
        _ ≤ 1 / (Q + 1) := by
            apply one_div_le_one_div_of_le hQ1
            have : (1 : ℝ) ≤ r.den := by exact_mod_cast hd0
            nlinarith
        _ ≤ L / N := by
            have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
            have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
            rw [div_le_div_iff₀ hQ1 hN0, one_mul]
            have := Nat.lt_div_mul_add (a := N) (show 0 < L by omega)
            have : (N : ℝ) < Q * L + L := by exact_mod_cast this
            linarith
    exact (mem_filter.1 hj).2 _ hmem hjmem
  · refine ⟨r.num, r.den, by omega, ?_, hcop, ?_⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).1 hden
    · rw [← hrcast]
      refine hr.trans ?_
      rw [sq]
      apply one_div_le_one_div_of_le (by positivity)
      have : (r.den : ℝ) ≤ Q := by exact_mod_cast hden
      nlinarith
