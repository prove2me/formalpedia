-- Prove2me | solution 1 for LefebvreVariations.lehmer_totient_of_le_20000
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T13:57:27.262094+00:00
-- url     : https://prove2.me/submissions/369ae27d-cf2f-4164-8321-9ae9b1e53633

import Mathlib.Data.Nat.Totient

set_option autoImplicit false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem solution (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ 20000)
    (hdvd : Nat.totient n ∣ n - 1) :
    Nat.Prime n := by
  let tests := ([5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 35, 49] : List ℕ).map
    (fun d => (d, d.totient))
  let phi (k : ℕ) := k / (k.primeFactors.prod fun p => p) * (k.primeFactors.prod fun p => p - 1)
  let passes (k : ℕ) := decide (2 ∣ k) || decide (k.Coprime (Nat.factorial 141)) ||
    tests.any (fun df => decide (df.1 ∣ k ∧ ¬df.2 ∣ k - 1)) ||
    decide (¬phi k ∣ k - 1 ∨ phi k = k - 1)
  have checked (block : ℕ) (hb : block < 100) :
      (List.range' (1 + 200 * block) 200).all passes = true := by
    iterate 100
      cases block
      · decide +kernel
      rename_i block
    omega
  have h := List.all_eq_true.mp (checked ((n - 1) / 200) (by omega)) n
    (List.mem_range'_1.mpr (by omega))
  simp only [passes, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  by_contra hc
  rcases h with ((he | hcop) | ht) | hφ
  · have hn2 : n ≠ 2 := fun e => hc (e ▸ Nat.prime_two)
    have ht := (Nat.totient_even (show 2 < n by omega)).two_dvd.trans hdvd
    omega
  · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hc
    have hsmall : n.minFac ≤ 141 := by
      by_contra! hbig
      have lower := Nat.mul_le_mul hbig hbig
      simp only [sq] at hsq
      omega
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop (Nat.minFac_dvd _)
      (Nat.dvd_factorial hp.pos hsmall))
  · obtain ⟨df, ht, hd, hbad⟩ := ht
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
    exact hbad ((Nat.totient_dvd_of_dvd hd).trans hdvd)
  · have hformula : phi n = n.totient := (Nat.totient_eq_div_primeFactors_mul n).symm
    rw [hformula] at hφ
    exact hφ.elim (fun h => h hdvd) (fun h => hc ((Nat.totient_eq_iff_prime (by omega)).mp h))

#print axioms solution
