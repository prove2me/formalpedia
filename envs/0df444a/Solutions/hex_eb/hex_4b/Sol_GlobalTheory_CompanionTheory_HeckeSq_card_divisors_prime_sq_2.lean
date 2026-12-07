-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HeckeSq.card_divisors_prime_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:40.569285+00:00
-- url     : https://prove2.me/submissions/ea3b4863-09b5-4178-906e-3de41f61a727

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSquareCoefficientLeDivisorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeSq
theorem solution {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((p ^ j) ^ 2).divisors.card = 2 * j + 1 := by
  rw [← pow_mul, mul_comm, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
