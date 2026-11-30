-- Prove2me | solution 1 for GlobalTheory.LogUIntg.good_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:46.165798+00:00
-- url     : https://prove2.me/submissions/aa9ed3e0-9487-45bc-864c-8de43ca99686

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg
namespace GlobalTheory.LogUIntg
theorem _root_.solution {n : ℕ} (c : ℤ) {f : MvPolynomial (Fin 2) ℤ} (hf : Good n f) :
    Good n (C c * f) := by
  intro i j h
  rw [coeff_C_mul, mul_left_comm]
  exact Dvd.dvd.mul_left (hf i j h) c
end GlobalTheory.LogUIntg
