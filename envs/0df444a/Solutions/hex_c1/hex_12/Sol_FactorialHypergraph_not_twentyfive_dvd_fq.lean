-- Prove2me | solution 1 for FactorialHypergraph.not_twentyfive_dvd_fq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:04.993609+00:00
-- url     : https://prove2.me/submissions/37ce5b56-45a0-4ef0-af50-ad4a16a33478

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_f8.hex_3a.Thm_FactorialHypergraph_five_dvd_fq_iff
import Theorems.hex_34.hex_be.Thm_FactorialHypergraph_fq_one_add_five_mul

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) : ¬ (25 ∣ fq i) := by
  intro h
  have h5 : (5 : ℕ) ∣ fq i := dvd_trans (by norm_num) h
  obtain ⟨t, ht⟩ : ∃ t, i = 1 + 5 * t := by
    have := (five_dvd_fq_iff i).mp h5
    exact ⟨i / 5, by omega⟩
  subst ht
  rw [fq_one_add_five_mul] at h
  have h' : (5 : ℕ) ∣ 1 + 5 * t + 5 * t ^ 2 := by
    have h25 : 5 * 5 ∣ 5 * (1 + 5 * t + 5 * t ^ 2) := by simpa using h
    exact (mul_dvd_mul_iff_left (by norm_num : (5 : ℕ) ≠ 0)).mp h25
  omega
end FactorialHypergraph
