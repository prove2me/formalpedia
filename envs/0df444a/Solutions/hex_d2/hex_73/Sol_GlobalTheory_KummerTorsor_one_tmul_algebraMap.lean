-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.one_tmul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:31.579827+00:00
-- url     : https://prove2.me/submissions/77b1d6d5-3047-4f7e-b408-19512d9ed60f

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective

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
theorem _root_.solution (r : B) :
    (1 : Alg φ) ⊗ₜ[B] algebraMap B (Alg φ) r = algebraMap B (Alg φ ⊗[B] Alg φ) r := by
  rw [Algebra.algebraMap_eq_smul_one r, Algebra.algebraMap_eq_smul_one r, TensorProduct.tmul_smul,
    Algebra.TensorProduct.one_def]
end GlobalTheory.KummerTorsor
