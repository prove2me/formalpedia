-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RSEuler.mulExt_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:39:24.22291+00:00
-- url     : https://prove2.me/submissions/bccf574b-5ffb-4d37-9316-3b6984b4bb52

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
namespace GlobalTheory.CompanionTheory.RSEuler
theorem _root_.solution (h : ℕ → ℕ → ℂ) (h0 : ∀ p, h p 0 = 1) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    mulExt h (p ^ e) = h p e := by
  rw [mulExt, if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (h0 p)]
end GlobalTheory.CompanionTheory.RSEuler
