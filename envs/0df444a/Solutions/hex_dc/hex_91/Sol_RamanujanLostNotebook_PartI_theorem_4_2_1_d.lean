-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_4_2_1_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:14:10.385919+00:00
-- url     : https://prove2.me/submissions/602adbe5-49d9-48e3-93a7-8584af10f067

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
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_4_2_1_d`

Title: Partition interpretation for v, residue 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Theorem 4.2.1, p. 110, eq. (4.2.11).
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
    ch04V (5 * n + 3) = -(ch04B 37 28 ((n : ℤ) - 0) + ch04B 37 22 ((n : ℤ) - 1)) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4C ℤ) = r4C ℂ := by
    simp only [r4C, map_mul, r4P_map, r4G_map]
  let s : ℕ → Prop := fun k => ¬ r4Triple 22 53 75 k
  let t : ℕ → Prop := fun k => ¬ r4Triple 47 28 75 k
  have hsec : r4SectionR 3 (r4C ℂ) =
      PowerSeries.map f (-PowerSeries.X * r4G ℤ s - r4G ℤ t) := by
    rw [map_sub, map_mul, map_neg, r4G_map, r4G_map, PowerSeries.map_X]
    dsimp only [s, t]
    exact r4C_section3
  have hcoeff := congrArg (fun P : PowerSeries ℂ => P.coeff n) hsec
  rw [r4SectionR, PowerSeries.coeff_mk, ← hmap, PowerSeries.coeff_map,
    PowerSeries.coeff_map] at hcoeff
  change ((r4C ℤ).coeff (5 * n + 3) : ℂ) =
    (((-PowerSeries.X * r4G ℤ s - r4G ℤ t).coeff n : ℤ) : ℂ) at hcoeff
  have he : (r4C ℤ).coeff (5 * n + 3) =
    (-PowerSeries.X * r4G ℤ s - r4G ℤ t).coeff n := by exact_mod_cast hcoeff
  rw [r4V_coeff, he]
  have hcong_s : r4G ℤ s = r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 22 ∨ m % 75 = 53)) := by
    dsimp only [s]
    apply r4G_congr
    intro m hm
    have h := gordonResidues_arithmetic 37 22 (by omega) (by omega) (by omega)
    unfold r4Triple
    rw [h.1 m hm, h.2.1 m hm, h.2.2 m hm]
    tauto
  have hcong_t : r4G ℤ t = r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 47 ∨ m % 75 = 28)) := by
    dsimp only [t]
    apply r4G_congr
    intro m hm
    have h := gordonResidues_arithmetic 37 28 (by omega) (by omega) (by omega)
    unfold r4Triple
    rw [h.1 m hm, h.2.1 m hm, h.2.2 m hm]
    tauto
  rw [hcong_s, hcong_t]
  rw [show -PowerSeries.X * r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 22 ∨ m % 75 = 53)) =
      -(PowerSeries.X^1 * r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 22 ∨ m % 75 = 53))) by ring]
  rw [map_sub, map_neg, PowerSeries.coeff_X_pow_mul']
  by_cases hn1 : 1 ≤ n
  · rw [if_pos hn1]
    have h1 : (r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 22 ∨ m % 75 = 53))).coeff (n-1) =
        ch04B 37 22 (((n-1):ℕ):ℤ) := by
      simpa [or_comm, or_left_comm, or_assoc] using gordon_partition_theorem_coeff 37 22 (n-1) (by omega) (by omega)
    have h2 : (r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 47 ∨ m % 75 = 28))).coeff n =
        ch04B 37 28 (n:ℤ) := by
      simpa [or_comm, or_left_comm, or_assoc] using gordon_partition_theorem_coeff 37 28 n (by omega) (by omega)
    rw [h1, h2]
    have hcast1 : (((n-1):ℕ):ℤ) = (n:ℤ) - 1 := by omega
    rw [hcast1]
    ring
  · rw [if_neg hn1]
    have hzero1 : ch04B 37 22 ((n:ℤ) - 1) = 0 := by
      unfold ch04B
      rw [if_pos (show (n:ℤ) - 1 < 0 by omega)]
    have h2 : (r4G ℤ (fun m => ¬(m % 75 = 0 ∨ m % 75 = 47 ∨ m % 75 = 28))).coeff n =
        ch04B 37 28 (n:ℤ) := by
      simpa [or_comm, or_left_comm, or_assoc] using gordon_partition_theorem_coeff 37 28 n (by omega) (by omega)
    rw [hzero1, h2]
    ring
