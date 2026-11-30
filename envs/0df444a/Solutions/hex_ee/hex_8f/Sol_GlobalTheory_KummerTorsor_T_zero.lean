-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.T_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:11.634052+00:00
-- url     : https://prove2.me/submissions/e4e10a54-4620-4dbe-826e-8fad8d1b1d3c

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_23.hex_94.Thm_GlobalTheory_KummerTorsor_gen_pow
import Theorems.hex_c9.hex_1a.Thm_GlobalTheory_KummerTorsor_algebraMap_tmul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
namespace GlobalTheory.KummerTorsor
theorem _root_.solution (c : L →₀ B) (hc : (c.sum fun f a => a • φ fun _ => f) = 1) : T φ c 0 = 1 := by
  rw [← map_one (algebraMap B (Alg φ ⊗[B] Alg φ)), ← hc, map_finsuppSum, T]
  refine Finsupp.sum_congr fun f _ => ?_
  rw [Nat.sub_zero, pow_zero, gen_pow, algebraMap_tmul_one, smul_eq_mul, map_mul, Algebra.smul_def]
end GlobalTheory.KummerTorsor
