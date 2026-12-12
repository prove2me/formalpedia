-- Prove2me | solution 1 for QuantumMarginalMonogamy.scott_hierarchy_Ek_vs_E1_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:09:29.030831+00:00
-- url     : https://prove2.me/submissions/39b03269-c621-4d9f-8dac-cdc8db33f9a2

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
import Theorems.hex_00.hex_7d.Thm_QuantumMarginalMonogamy_subadditivity_list_induction

open QuantumMarginalMonogamy

theorem solution {α : Type}
    (S : List α → Int) (subset : List α) (d dk s1 : Int)
    (hd : 2 ≤ d) (hdk_eq : dk = d * (dk / d)) (hdk_pos : 0 < dk / d)
    (h_nil : S [] = 0)
    (h_pair : ∀ (x : α) (xs : List α), S (x :: xs) ≤ S [x] + S xs)
    (h_avg : sumList (subset.map (fun x => S [x])) ≤ (subset.length : Int) * s1) :
    let E1_num := d * s1
    let Ek_num := dk * S subset
    Ek_num ≤ (subset.length : Int) * (dk / d) * E1_num := by
  intro E1_num Ek_num
  have hind : S subset ≤ sumList (subset.map (fun x => S [x])) :=
    subadditivity_list_induction S h_nil h_pair subset
  have hsub : S subset ≤ (subset.length : Int) * s1 := by omega
  have hmul : (dk / d) * S subset ≤ (dk / d) * ((subset.length : Int) * s1) :=
    Int.mul_le_mul_of_nonneg_left hsub (by omega)
  have hd_mul : d * ((dk / d) * S subset) ≤ d * ((dk / d) * ((subset.length : Int) * s1)) :=
    Int.mul_le_mul_of_nonneg_left hmul (by omega)
  have hL : Ek_num = d * ((dk / d) * S subset) := by grind
  have hR : (subset.length : Int) * (dk / d) * E1_num = d * ((dk / d) * ((subset.length : Int) * s1)) := by grind
  omega
