-- Prove2me | solution 1 for FactorialHypergraph.Gpoly_primitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:47.611873+00:00
-- url     : https://prove2.me/submissions/c07f4ba5-b97a-4ac8-b639-4b80478bf153

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_35.hex_a8.Thm_FactorialHypergraph_four_mul_fq_add_five


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m a : ℕ} (_hm : 0 < m) (hdvd : m ∣ fq a) {p : ℕ} (hp : p.Prime)
    (h1 : p ∣ m) (h2 : p ∣ 2 * a + 3) : ¬ (p ∣ fq a / m) := by
  intro h3
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h3
  have hfa : fq a = m * (fq a / m) := (Nat.mul_div_cancel' hdvd).symm
  have hsq : p * p ∣ fq a := ⟨u * v, by rw [hfa, hv, hu]; ring⟩
  have hsq2 : p * p ∣ (2 * a + 3) ^ 2 := by
    obtain ⟨w, hw⟩ := h2
    exact ⟨w * w, by rw [hw]; ring⟩
  have hkey : p * p ∣ 5 := by
    have h5 : (2 * a + 3) ^ 2 = 4 * fq a + 5 := (four_mul_fq_add_five a).symm
    have hd4 : p * p ∣ 4 * fq a := Dvd.dvd.mul_left hsq 4
    have hsub : p * p ∣ (4 * fq a + 5) - 4 * fq a := Nat.dvd_sub (h5 ▸ hsq2) hd4
    simpa using hsub
  have hple : p * p ≤ 5 := Nat.le_of_dvd (by norm_num) hkey
  have hp2 : 2 ≤ p := hp.two_le
  have hp5 : p ≤ 5 := by nlinarith
  interval_cases p <;> omega
end FactorialHypergraph
