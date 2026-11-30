-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.two_n_N_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:42:39.413949+00:00
-- url     : https://prove2.me/submissions/c13ee726-a24e-4b68-b705-1a38f5a4a5e0

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
import Theorems.hex_1e.hex_1b.Thm_DiscreteGroups_sglob_DzDig_pow_le_two_pow
import Theorems.hex_c4.hex_a6.Thm_DiscreteGroups_sglob_DzDig_sq_le_totient
import Theorems.hex_c0.hex_69.Thm_DiscreteGroups_sglob_DzDig_card_primeFactors_pos
import Theorems.hex_eb.hex_8b.Thm_DiscreteGroups_sglob_DzDig_two_pow_card_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (h16 : 16 * n ^ 2 < p) :
    2 * n * (p ^ n - 1) < (p - 1) * (p ^ n - 1).totient := by
  have hp2 := hp.two_le
  have hpn : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hp4 : 4 ≤ p ^ 2 := by nlinarith
  have hN2 : 2 ≤ p ^ n - 1 := by omega
  have hsq := sq_le_totient hN2
  have hw1 := card_primeFactors_pos hN2
  have hω := two_pow_card_le (show 0 < p ^ n - 1 by omega)
  have hφ : 0 < (p ^ n - 1).totient := Nat.totient_pos.mpr (by omega)
  have hwp : 2 * #(p ^ n - 1).primeFactors < p := by
    by_contra hc
    push_neg at hc
    have : 2 ^ p < 2 ^ p :=
      calc 2 ^ p ≤ 2 ^ (2 * #(p ^ n - 1).primeFactors) := Nat.pow_le_pow_right (by norm_num) hc
        _ = (2 ^ #(p ^ n - 1).primeFactors) ^ 2 := by ring
        _ ≤ (p ^ n - 1) ^ 2 := Nat.pow_le_pow_left hω 2
        _ < (p ^ n) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
        _ = p ^ (2 * n) := by ring
        _ ≤ 2 ^ p := pow_le_two_pow (by omega) h16
    exact lt_irrefl _ this
  have h16' : 16 * n ^ 2 ≤ p - 1 := by omega
  have hw2 : 2 * #(p ^ n - 1).primeFactors - 1 < p - 1 := by omega
  have hlt : 16 * n ^ 2 * (2 * #(p ^ n - 1).primeFactors - 1) < (p - 1) * (p - 1) :=
    calc 16 * n ^ 2 * (2 * #(p ^ n - 1).primeFactors - 1)
        ≤ (p - 1) * (2 * #(p ^ n - 1).primeFactors - 1) := Nat.mul_le_mul_right _ h16'
      _ < (p - 1) * (p - 1) := Nat.mul_lt_mul_of_pos_left hw2 (by omega)
  have hsq2 : (2 * n * (p ^ n - 1)) ^ 2 < ((p - 1) * (p ^ n - 1).totient) ^ 2 :=
    calc (2 * n * (p ^ n - 1)) ^ 2 = 4 * n ^ 2 * (p ^ n - 1) ^ 2 := by ring
      _ ≤ 4 * n ^ 2 * (4 * (2 * #(p ^ n - 1).primeFactors - 1) * (p ^ n - 1).totient ^ 2) :=
          Nat.mul_le_mul_left _ hsq
      _ = (16 * n ^ 2 * (2 * #(p ^ n - 1).primeFactors - 1)) * (p ^ n - 1).totient ^ 2 := by ring
      _ < ((p - 1) * (p - 1)) * (p ^ n - 1).totient ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hlt (pow_pos hφ 2)
      _ = ((p - 1) * (p ^ n - 1).totient) ^ 2 := by ring
  by_contra hc
  push_neg at hc
  exact absurd hsq2 (not_lt.mpr (Nat.pow_le_pow_left hc 2))
end DiscreteGroups.sglob.DzDig
