-- Prove2me | solution 1 for FactorialHypergraph.card_le_two_of_dvd_fq_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:46:56.624953+00:00
-- url     : https://prove2.me/submissions/9694309b-90b6-490f-a8db-e1945d122568

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_a3.hex_e9.Thm_FactorialHypergraph_two_not_dvd_fq
import Theorems.hex_f8.hex_3a.Thm_FactorialHypergraph_five_dvd_fq_iff
import Theorems.hex_71.hex_a3.Thm_FactorialHypergraph_card_rootsMod_eq_zero_or_two
import Theorems.hex_b9.hex_73.Thm_FactorialHypergraph_card_le_card_rootsMod

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < q) (hdvd : ∀ i ∈ s, q ∣ fq i) : s.card ≤ 2 := by
  classical
  by_cases hq2 : q = 2
  · have hempty : s = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro i hi
      exact two_not_dvd_fq i (hq2 ▸ hdvd i hi)
    simp [hempty]
  by_cases hq5 : q = 5
  · have hsub : s ⊆ {1} := by
      intro i hi
      have h1 : (5 : ℕ) ∣ fq i := hq5 ▸ hdvd i hi
      have h2 : i % 5 = 1 := (five_dvd_fq_iff i).mp h1
      have h3 : i < 5 := hq5 ▸ hs i hi
      have h4 : i = 1 := by omega
      simp [h4]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  haveI := Fact.mk hq
  have hle : s.card ≤ (rootsMod q).card := by
    refine card_le_card_rootsMod hq5 (le_refl 1) s ?_ ?_
    · intro i hi j hj hij
      change i % (q ^ 1) = j % (q ^ 1) at hij
      have h1 : i % q = j % q := by simpa only [pow_one] using hij
      rwa [Nat.mod_eq_of_lt (hs i hi), Nat.mod_eq_of_lt (hs j hj)] at h1
    · intro i hi
      simpa [pow_one] using hdvd i hi
  rcases card_rootsMod_eq_zero_or_two q hq2 hq5 with h | h <;> omega
end FactorialHypergraph
