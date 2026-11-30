-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.coeff_monicOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:48:33.365899+00:00
-- url     : https://prove2.me/submissions/650f6910-3393-48ec-846d-4d701e1fa51e

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {R : Type} [CommRing R] {d m : ℕ} (v : Fin d × Fin (m + 1) → R) :
    (monicOf v).coeff d = 1 := by
  rw [monicOf, coeff_add, coeff_X_pow_self, finsetSum_coeff, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [coeff_C_mul_X_pow, if_neg i.2.ne']
end GlobalTheory.FactorCertificate
