-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_8_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:46.757316+00:00
-- url     : https://prove2.me/submissions/8706f4a7-124d-4c33-a3d9-7d949012ca2e

import Definitions.hex_92.hex_2b.Def_RamanujanLostNotebook_PartI_ch08_ch08Gaussian
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_db.hex_44.Def_RNotes_P2M_PartI_ch08_gaussian_sum_aux
import Theorems.hex_b0.hex_f2.Thm_RamanujanLostNotebook_PartI_lemma_8_2_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_8_2_3`

Title: Gaussian formula for signed denominator continuants.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.3, p. 201, eq. (8.2.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (N v : ℕ) (hN : 1 ≤ N) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hindex : (N : ℤ) - 1 = 3 * (v : ℤ) + epsilon) :
    HasSum (fun nr : ℕ × ℕ =>
      let n := nr.1
      let r := nr.2
      (if (epsilon - (n : ℤ) - (r : ℤ)) % 3 = 0 then
        (-1 : ℂ) ^ ((epsilon - (n : ℤ) - (r : ℤ)) / 3) * q ^ (n * (n + 1) / 2 + r * (r - 1) / 2) *
          ch08Gaussian q ((n : ℤ) + 1) r * ch08Gaussian (q ^ 3) ((n : ℤ) + ((N : ℤ) - 1 - (n : ℤ) - (r : ℤ)) / 3) n
      else 0) -
      (if (epsilon - 1 - (n : ℤ) - (r : ℤ)) % 3 = 0 then
        (-1 : ℂ) ^ ((epsilon - 1 - (n : ℤ) - (r : ℤ)) / 3) * q ^ (n * (n + 3) / 2 + r * (r - 1) / 2) *
          ch08Gaussian q ((n : ℤ) + 1) r * ch08Gaussian (q ^ 3) ((n : ℤ) + ((N : ℤ) - 2 - (n : ℤ) - (r : ℤ)) / 3) n
      else 0)) ((-1 : ℂ) ^ v * ch08Q q 0 N) := by
  let f : ℕ × ℕ → ℂ := fun nr =>
    let n := nr.1
    let r := nr.2
    (if (epsilon - (n : ℤ) - (r : ℤ)) % 3 = 0 then
      (-1 : ℂ) ^ ((epsilon - (n : ℤ) - (r : ℤ)) / 3) * q ^ (n * (n + 1) / 2 + r * (r - 1) / 2) *
        ch08Gaussian q ((n : ℤ) + 1) r * ch08Gaussian (q ^ 3) ((n : ℤ) + ((N : ℤ) - 1 - (n : ℤ) - (r : ℤ)) / 3) n
    else 0)
  let g : ℕ × ℕ → ℂ := fun nr =>
    let n := nr.1
    let r := nr.2
    (if (epsilon - 1 - (n : ℤ) - (r : ℤ)) % 3 = 0 then
      (-1 : ℂ) ^ ((epsilon - 1 - (n : ℤ) - (r : ℤ)) / 3) * q ^ (n * (n + 3) / 2 + r * (r - 1) / 2) *
        ch08Gaussian q ((n : ℤ) + 1) r * ch08Gaussian (q ^ 3) ((n : ℤ) + ((N : ℤ) - 2 - (n : ℤ) - (r : ℤ)) / 3) n
    else 0)
  change HasSum (fun p => f p - g p) ((-1 : ℂ) ^ v * ch08Q q 0 N)
  have hf : HasSum f ((-1 : ℂ) ^ v * ch08P q 0 N) := by
    simpa only [f] using lemma_8_2_2 q hq N v epsilon he hindex
  set N' := N - 1 with hN'def
  have hN' : N = N' + 1 := by omega
  have hNsub : N - 1 = N' := by omega
  have hNcast : (N : ℤ) - 2 = (N' : ℤ) - 1 := by omega
  have hindex' : (N' : ℤ) - 1 = 3 * (v : ℤ) + (epsilon - 1) := by omega
  have hsupp_g : ∀ p ∉ Finset.range N' ×ˢ Finset.range N', g p = 0 := by
    intro p hp
    obtain ⟨n, r⟩ := p
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    simp only [g]
    by_cases hdiv : (epsilon - 1 - (n:ℤ) - (r:ℤ)) % 3 = 0
    · rw [if_pos hdiv]
      have hle : N' ≤ n + r := by omega
      have ht : ((N:ℤ) - 2 - (n:ℤ) - (r:ℤ)) ≤ -1 := by omega
      have hu : (n:ℤ) + ((N:ℤ) - 2 - (n:ℤ) - (r:ℤ)) / 3 < (n:ℤ) := by omega
      rw [ch08Gaussian_neg (q^3) _ n hu]
      simp
    · rw [if_neg hdiv]
  have hrow_g : ∀ n ∈ Finset.range N',
      (∑ r ∈ Finset.range N', g (n, r)) =
        (-1:ℂ)^v * q^n * PowerSeries.coeff N' (Fser q n) := by
    intro n hn
    have hn' : n < N' := Finset.mem_range.mp hn
    have htri : n * (n + 3) / 2 = tri n + n := by
      simp only [tri]
      rw [show n * (n + 3) = n * (n + 1) + 2 * n by ring]
      rw [Nat.add_mul_div_left (n * (n + 1)) n (by norm_num : 0 < 2)]
    have hgcell : ∀ r, g (n, r) = q^n * (q ^ tri n *
        (if (epsilon - 1 - (n:ℤ) - (r:ℤ)) % 3 = 0 then
          (-1:ℂ) ^ ((epsilon - 1 - (n:ℤ) - (r:ℤ))/3) * q ^ btri r *
            ch08Gaussian q ((n:ℤ) + 1) r *
            ch08Gaussian (q^3) ((n:ℤ) + ((N':ℤ) - 1 - (n:ℤ) - (r:ℤ))/3) n else 0)) := by
      intro r
      simp only [g]
      by_cases hdiv : (epsilon - 1 - (n:ℤ) - (r:ℤ)) % 3 = 0
      · rw [if_pos hdiv, if_pos hdiv]
        rw [htri, hNcast]
        rw [show r * (r - 1) / 2 = btri r by rfl]
        rw [pow_add, pow_add]
        ring
      · rw [if_neg hdiv, if_neg hdiv]
        simp
    rw [Finset.sum_congr rfl (fun r _ => hgcell r)]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hrow' := row_eq (q := q) hq N' v (epsilon - 1) hindex' n hn'
    rw [hrow']
    ring
  have hg : HasSum g
      ((-1:ℂ)^v * ∑ n ∈ Finset.range N', q^n * PowerSeries.coeff N' (Fser q n)) := by
    have hmain : HasSum g (∑ p ∈ Finset.range N' ×ˢ Finset.range N', g p) :=
      hasSum_sum_of_ne_finset_zero hsupp_g
    have heq : (∑ p ∈ Finset.range N' ×ˢ Finset.range N', g p) =
        (-1:ℂ)^v * ∑ n ∈ Finset.range N', q^n * PowerSeries.coeff N' (Fser q n) := by
      rw [Finset.sum_product]
      rw [Finset.sum_congr rfl hrow_g]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [← heq]
    exact hmain
  have hSPhi : SPhi82 q N =
      ch08P q 0 N - ∑ n ∈ Finset.range N', q^n * PowerSeries.coeff N' (Fser q n) := by
    rw [SPhi82]
    have hcoeff : ∀ n, PowerSeries.coeff N (Phi82 q n) =
        PowerSeries.coeff N (Fser q n) - q^n * PowerSeries.coeff (N-1) (Fser q n) := by
      intro n
      unfold Phi82
      rw [sub_mul, one_mul, map_sub]
      have h2 : PowerSeries.coeff N (PowerSeries.C (q^n) * PowerSeries.X * Fser q n) =
          q^n * PowerSeries.coeff (N-1) (Fser q n) := by
        rw [show PowerSeries.C (q^n) * PowerSeries.X * Fser q n =
            PowerSeries.C (q^n) * (PowerSeries.X ^ 1 * Fser q n) by ring]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        rw [if_pos hN]
      rw [h2]
    rw [Finset.sum_congr rfl (fun n _ => hcoeff n)]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [← SF, SF_eq, ch08P_zero]
    · rw [hNsub]
      rw [show N + 1 = N' + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [coeff_Fser_le q N' N' le_rfl, coeff_Fser_le q (N'+1) N' (by omega)]
      simp
  have hQ : SPhi82 q N = ch08Q q 0 N := by
    rw [SPhi82_eq q N hN, ch08Q_zero]
  have hdiff : ch08P q 0 N -
      ∑ n ∈ Finset.range N', q^n * PowerSeries.coeff N' (Fser q n) = ch08Q q 0 N := by
    rw [← hSPhi, hQ]
  have hval : (-1:ℂ)^v * ch08P q 0 N -
      (-1:ℂ)^v * (∑ n ∈ Finset.range N', q^n * PowerSeries.coeff N' (Fser q n)) =
      (-1:ℂ)^v * ch08Q q 0 N := by
    rw [← mul_sub, hdiff]
  have hsub := hf.sub hg
  rwa [hval] at hsub
