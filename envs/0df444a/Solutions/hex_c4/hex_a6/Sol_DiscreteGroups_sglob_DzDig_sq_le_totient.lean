-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.sq_le_totient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:11:56.878228+00:00
-- url     : https://prove2.me/submissions/27e088c6-dfdb-4df4-8b00-ffaddb924fe7

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
import Theorems.hex_0a.hex_1d.Thm_DiscreteGroups_sglob_DzDig_prod_sq_le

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
theorem _root_.solution {N : ℕ} (hN : 2 ≤ N) :
    N ^ 2 ≤ 4 * (2 * #N.primeFactors - 1) * N.totient ^ 2 := by
  have hNpos : 0 < N := by omega
  have hSp : ∀ q ∈ N.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hSne : N.primeFactors.Nonempty := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩⟩
  have key := prod_sq_le N.primeFactors hSp hSne
  have htot := Nat.totient_mul_prod_primeFactors N
  have hQ : 0 < ∏ q ∈ N.primeFactors, (q - 1) :=
    prod_pos (fun q hq => by have := (hSp q hq).two_le; omega)
  have h1 : (N * ∏ q ∈ N.primeFactors, (q - 1)) ^ 2
      ≤ (4 * (2 * #N.primeFactors - 1) * N.totient ^ 2) * (∏ q ∈ N.primeFactors, (q - 1)) ^ 2 := by
    rw [← htot]
    calc (N.totient * ∏ q ∈ N.primeFactors, q) ^ 2
        = N.totient ^ 2 * (∏ q ∈ N.primeFactors, q) ^ 2 := by ring
      _ ≤ N.totient ^ 2 * (4 * (2 * #N.primeFactors - 1) * (∏ q ∈ N.primeFactors, (q - 1)) ^ 2) :=
          Nat.mul_le_mul_left _ key
      _ = _ := by ring
  rw [mul_pow] at h1
  exact Nat.le_of_mul_le_mul_right h1 (pow_pos hQ 2)
end DiscreteGroups.sglob.DzDig
