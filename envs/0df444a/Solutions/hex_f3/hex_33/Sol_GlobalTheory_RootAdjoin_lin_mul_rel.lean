-- Prove2me | solution 1 for GlobalTheory.RootAdjoin.lin_mul_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:16:06.150587+00:00
-- url     : https://prove2.me/submissions/5b67a289-89be-4c66-bcaa-af0bbe300be3

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
import Theorems.hex_22.hex_11.Thm_GlobalTheory_RootAdjoin_wt_add_single
import Theorems.hex_95.hex_f9.Thm_GlobalTheory_RootAdjoin_lin_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
open GlobalTheory GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)
namespace GlobalTheory.RootAdjoin
theorem _root_.solution (hn : 0 < n) (p : MvPolynomial (Fin r) R) (i : Fin r) :
    lin n x (p * (X i ^ n - C (x i))) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [mul_sub, X_pow_eq_monomial, monomial_mul, mul_one, mul_comm (monomial b c) (C (x i)),
      C_mul_monomial, map_sub, lin_monomial, lin_monomial, wt_add_single n x hn]
    ring
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
end GlobalTheory.RootAdjoin
