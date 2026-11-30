-- Prove2me | solution 1 for GlobalTheory.RootAdjoin.injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:31:26.608992+00:00
-- url     : https://prove2.me/submissions/f4317872-4a02-4058-befd-478e8ad0fc86

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_RootAdjoin_wt_zero
import Theorems.hex_95.hex_f9.Thm_GlobalTheory_RootAdjoin_lin_monomial
import Theorems.hex_f5.hex_a6.Thm_GlobalTheory_RootAdjoin_lin_rel
import Theorems.hex_85.hex_db.Thm_GlobalTheory_RootAdjoin_algebraMap_eq_mk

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
theorem _root_.solution (hn : 0 < n) :
    Function.Injective (algebraMap R (MvPolynomial (Fin r) R ⧸ rel n x)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [algebraMap_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hc
  have := lin_rel n x hn hc
  rwa [C_apply, lin_monomial, wt_zero, mul_one] at this
end GlobalTheory.RootAdjoin
