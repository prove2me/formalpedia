-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.mulExt_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:05:07.798667+00:00
-- url     : https://prove2.me/submissions/9167bd92-7c39-4b31-85b6-5a7e4fccfc6f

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
theorem solution (h : ℕ → ℕ → ℂ) (h0 : ∀ p, h p 0 = 1) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    mulExt h (p ^ e) = h p e := by
  cases e with
  | zero => simp [mulExt, h0]
  | succ e =>
    simp only [mulExt, pow_ne_zero _ hp.ne_zero, if_false, hp.factorization_pow]
    rw [Finsupp.prod_single_index (h0 p)]
