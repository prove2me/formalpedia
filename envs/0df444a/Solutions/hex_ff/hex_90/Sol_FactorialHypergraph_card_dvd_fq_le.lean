-- Prove2me | solution 1 for FactorialHypergraph.card_dvd_fq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:09:06.700378+00:00
-- url     : https://prove2.me/submissions/60d45eb3-790d-4ebb-b484-89ab8b48f544

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_71.hex_a3.Thm_FactorialHypergraph_card_rootsMod_eq_zero_or_two
import Theorems.hex_57.hex_8f.Thm_FactorialHypergraph_fq_modEq
import Theorems.hex_b9.hex_73.Thm_FactorialHypergraph_card_le_card_rootsMod
import Theorems.hex_d5.hex_7e.Thm_FactorialHypergraph_card_filter_mod_le

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (N : ℕ) : ((Finset.Icc 1 N).filter (fun i => p ^ a ∣ fq i)).card ≤ (N / p ^ a + 1) * 2 := by
  classical
  have hp' : Nat.Prime p := Fact.out
  set M : ℕ := p ^ a with hM
  have hMpos : 0 < M := pow_pos hp'.pos a
  set s : Finset ℕ := (Finset.Icc 1 N).filter (fun i => M ∣ fq i) with hs
  have hfiber : ∀ b ∈ Finset.image (fun i => i % M) s, {i ∈ s | i % M = b}.card ≤ N / M + 1 := by
    intro b _
    refine le_trans (Finset.card_le_card ?_) (card_filter_mod_le M N b)
    intro i hi
    simp only [Finset.mem_filter, hs] at hi ⊢
    exact ⟨hi.1.1, hi.2⟩
  have hmain := Finset.card_le_mul_card_image s (N / M + 1) hfiber
  have himage : (Finset.image (fun i => i % M) s).card ≤ 2 := by
    have hle : (Finset.image (fun i => i % M) s).card ≤ (rootsMod p).card := by
      refine card_le_card_rootsMod hp5 ha _ ?_ ?_
      · intro r hr r' hr' hrr'
        simp only [Finset.mem_image, hs] at hr hr'
        obtain ⟨i, -, rfl⟩ := hr
        obtain ⟨j, -, rfl⟩ := hr'
        have h1 : i % M < M := Nat.mod_lt _ hMpos
        have h2 : j % M < M := Nat.mod_lt _ hMpos
        unfold Nat.ModEq at hrr'
        rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hrr'
      · intro r hr
        simp only [Finset.mem_image, hs, Finset.mem_filter] at hr
        obtain ⟨i, hi, rfl⟩ := hr
        have hcong : fq (i % M) ≡ fq i [MOD M] := fq_modEq (Nat.mod_modEq i M)
        have h0 : fq i ≡ 0 [MOD M] := (Nat.modEq_zero_iff_dvd).mpr hi.2
        exact (Nat.modEq_zero_iff_dvd).mp (hcong.trans h0)
    rcases card_rootsMod_eq_zero_or_two p hp2 hp5 with h | h <;> omega
  calc s.card ≤ (N / M + 1) * (Finset.image (fun i => i % M) s).card := hmain
    _ ≤ (N / M + 1) * 2 := Nat.mul_le_mul_left _ himage
end FactorialHypergraph
