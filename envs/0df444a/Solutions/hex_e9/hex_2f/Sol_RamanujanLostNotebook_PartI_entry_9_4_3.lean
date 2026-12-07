-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T19:05:37.431881+00:00
-- url     : https://prove2.me/submissions/8596ddfe-edbf-43b2-998c-c4270adb3a22

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Theorems.hex_92.hex_d7.Thm_RamanujanLostNotebook_PartI_entry_9_4_2
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_3`

Title: Odd-index product denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.3, p. 233, eq. (9.4.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n * ((2 * n) + 1))) / (qPoch (-q) q ((2 * n) + 1)))) ∧
    Summable (ch09GTerm q 1) ∧
    (∑' n : ℕ, ((q ^ (n * ((2 * n) + 1))) / (qPoch (-q) q ((2 * n) + 1)))) = (ch09G q 1) := by
  obtain ⟨hs, hg, heq⟩ := entry_9_4_2 q hq
  let f : ℕ → ℂ := fun n =>
    (-1 : ℂ)^n * q^(n*(n+1)/2) / qPoch (-q) q n
  change Summable f at hs
  change (∑' n, f n) = ch09G q 1 at heq
  have he : Summable (fun n : ℕ => f (2*n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hp (n : ℕ) : qPoch (-q) q (2*n+1) =
      qPoch (-q) q (2*n) * (1 + q^(2*n+1)) := by
    unfold qPoch
    rw [Finset.prod_range_succ, pow_succ]
    ring
  have hn (n : ℕ) : qPoch (-q) q n ≠ 0 := by
    unfold qPoch
    rw [← RNotes.finiteQPoch_eq_prod_range]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q
      (by simpa only [norm_neg] using hq) hq n
  have hpair (n : ℕ) : f (2*n) + f (2*n+1) =
      q^(n*(2*n+1)) / qPoch (-q) q (2*n+1) := by
    have h₁ : (2*n)* (2*n+1)/2 = n*(2*n+1) := by
      rw [show (2*n)*(2*n+1) = 2*(n*(2*n+1)) by ring]
      omega
    have h₂ : (2*n+1)*(2*n+1+1)/2 =
        n*(2*n+1)+(2*n+1) := by
      rw [show (2*n+1)*(2*n+1+1) =
        2*(n*(2*n+1)+(2*n+1)) by ring]
      omega
    have hsign : (-1 : ℂ)^(2*n) = 1 := by
      rw [pow_mul]
      norm_num
    have hsign' : (-1 : ℂ)^(2*n+1) = -1 := by
      rw [pow_succ, hsign, one_mul]
    dsimp only [f]
    rw [h₁, h₂, hsign, hsign', pow_add, hp]
    have hfac : 1 + q^(2*n+1) ≠ 0 := by
      intro hz
      apply hn (2*n+1)
      rw [hp, hz, mul_zero]
    field_simp [hn, hfac]
    <;> ring
  refine ⟨(he.add ho).congr hpair, hg, ?_⟩
  calc
    _ = ∑' n : ℕ, (f (2*n) + f (2*n+1)) :=
      tsum_congr (fun n => (hpair n).symm)
    _ = (∑' n : ℕ, f (2*n)) + (∑' n : ℕ, f (2*n+1)) :=
      he.tsum_add ho
    _ = ∑' n : ℕ, f n := tsum_even_add_odd he ho
    _ = ch09G q 1 := heq
