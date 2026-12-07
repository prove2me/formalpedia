-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.mulExt_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:13:42.439578+00:00
-- url     : https://prove2.me/submissions/10f10466-afa6-474d-a3a3-ef0b94de9542

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset
theorem solution (h : ℕ → ℕ → ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    mulExt h (m * n) = mulExt h m * mulExt h n := by
  by_cases hm : m = 0
  · simp [mulExt, hm]
  · by_cases hn : n = 0
    · simp [mulExt, hn]
    · simp only [mulExt, mul_eq_zero, hm, hn, or_self, if_false, Nat.factorization_mul hm hn]
      have hdisj : Disjoint m.factorization.support n.factorization.support := by
        rw [Finset.disjoint_left]
        intro p hpm hpn
        have hp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hpm)
        have hdm : p ∣ m := Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hpm)
        have hdn : p ∣ n := Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hpn)
        exact hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hdm hdn)
      exact Finsupp.prod_add_index_of_disjoint (g := h) hdisj
