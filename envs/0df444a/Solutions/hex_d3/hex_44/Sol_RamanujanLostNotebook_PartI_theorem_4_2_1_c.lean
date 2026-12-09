-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_4_2_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:14:08.048671+00:00
-- url     : https://prove2.me/submissions/b924ad71-8906-4b24-86e0-37f29dea2940

import Definitions.hex_b1.hex_3a.Def_RamanujanLostNotebook_PartI_ch04_ch04B
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Mathlib
import Theorems.hex_9d.hex_d1.Thm_RamanujanLostNotebook_PartI_corollary_4_2_1_e
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_bc.hex_a2.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_bridge

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_4_2_1_c`

Title: Partition interpretation for v, residue 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Theorem 4.2.1, p. 110, eq. (4.2.10).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
theorem solution (n : ℕ) :
    ch04V (5 * n + 2) = -(ch04B 37 23 ((n : ℤ) - 1) - ch04B 37 2 ((n : ℤ) - 8)) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4C ℤ) = r4C ℂ := by
    simp only [r4C, map_mul, r4P_map, r4G_map]
  let s : ℕ → Prop := fun k => ¬ r4Triple 52 23 75 k
  let t : ℕ → Prop := fun k => ¬ r4Triple 2 73 75 k
  have hsec : r4SectionR 2 (r4C ℂ) =
      PowerSeries.map f (-PowerSeries.X * r4G ℤ s + PowerSeries.X ^ 8 * r4G ℤ t) := by
    rw [map_add, map_mul, map_neg, map_mul, map_pow, PowerSeries.map_X, r4G_map, r4G_map]
    dsimp only [s, t]
    exact r4C_section2
  have hcoeff := congrArg (fun P : PowerSeries ℂ => P.coeff n) hsec
  rw [r4SectionR, PowerSeries.coeff_mk, ← hmap, PowerSeries.coeff_map,
    PowerSeries.coeff_map] at hcoeff
  change ((r4C ℤ).coeff (5 * n + 2) : ℂ) =
    (((-PowerSeries.X * r4G ℤ s + PowerSeries.X ^ 8 * r4G ℤ t).coeff n : ℤ) : ℂ) at hcoeff
  have he : (r4C ℤ).coeff (5 * n + 2) =
    (-PowerSeries.X * r4G ℤ s + PowerSeries.X ^ 8 * r4G ℤ t).coeff n := by exact_mod_cast hcoeff
  rw [r4V_coeff, he]
  have hcong_s : r4G ℤ s = r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 52 ∨ m % 75 = 23)) := by
    dsimp only [s]
    apply r4G_congr
    intro m hm
    have h := gordonResidues_arithmetic 37 23 (by omega) (by omega) (by omega)
    unfold r4Triple
    rw [h.1 m hm, h.2.1 m hm, h.2.2 m hm]
    tauto
  have hcong_t : r4G ℤ t = r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 2 ∨ m % 75 = 73)) := by
    dsimp only [t]
    apply r4G_congr
    intro m hm
    have h := gordonResidues_arithmetic 37 2 (by omega) (by omega) (by omega)
    unfold r4Triple
    rw [h.1 m hm, h.2.1 m hm, h.2.2 m hm]
    tauto
  rw [hcong_s, hcong_t]
  rw [show -PowerSeries.X * r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 52 ∨ m % 75 = 23)) =
      -(PowerSeries.X^1 * r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 52 ∨ m % 75 = 23))) by ring]
  rw [map_add, map_neg, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  by_cases hn1 : 1 ≤ n
  · by_cases hn8 : 8 ≤ n
    · rw [if_pos hn1, if_pos hn8]
      have h1 : (r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 52 ∨ m % 75 = 23))).coeff (n-1) =
          ch04B 37 23 (((n-1):ℕ):ℤ) := by
        simpa [or_comm, or_left_comm, or_assoc] using gordon_partition_theorem_coeff 37 23 (n-1) (by omega) (by omega)
      have h2 : (r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 2 ∨ m % 75 = 73))).coeff (n-8) =
          ch04B 37 2 (((n-8):ℕ):ℤ) := by
        simpa [or_comm, or_left_comm, or_assoc] using gordon_partition_theorem_coeff 37 2 (n-8) (by omega) (by omega)
      rw [h1, h2]
      have hcast1 : (((n-1):ℕ):ℤ) = (n:ℤ) - 1 := by omega
      have hcast2 : (((n-8):ℕ):ℤ) = (n:ℤ) - 8 := by omega
      rw [hcast1, hcast2]
      ring
    · rw [if_pos hn1, if_neg hn8]
      have h1 : (r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 52 ∨ m % 75 = 23))).coeff (n-1) =
          ch04B 37 23 (((n-1):ℕ):ℤ) := by
        simpa [or_comm, or_left_comm, or_assoc] using gordon_partition_theorem_coeff 37 23 (n-1) (by omega) (by omega)
      have hzero : ch04B 37 2 ((n:ℤ) - 8) = 0 := by
        unfold ch04B
        rw [if_pos (show (n:ℤ) - 8 < 0 by omega)]
      rw [h1, hzero]
      have hcast1 : (((n-1):ℕ):ℤ) = (n:ℤ) - 1 := by omega
      rw [hcast1]
      ring
  · rw [if_neg hn1, if_neg (show ¬ 8 ≤ n by omega)]
    have hzero1 : ch04B 37 23 ((n:ℤ) - 1) = 0 := by
      unfold ch04B
      rw [if_pos (show (n:ℤ) - 1 < 0 by omega)]
    have hzero2 : ch04B 37 2 ((n:ℤ) - 8) = 0 := by
      unfold ch04B
      rw [if_pos (show (n:ℤ) - 8 < 0 by omega)]
    rw [hzero1, hzero2]
    ring
