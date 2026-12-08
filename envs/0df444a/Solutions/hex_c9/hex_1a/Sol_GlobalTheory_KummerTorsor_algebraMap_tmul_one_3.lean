-- Prove2me | solution 3 for GlobalTheory.KummerTorsor.algebraMap_tmul_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:49.460561+00:00
-- url     : https://prove2.me/submissions/67ff6f5d-c106-455b-b09c-061cb911adb7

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
theorem solution (r : B) :
    algebraMap B (Alg φ) r ⊗ₜ[B] (1 : Alg φ) = algebraMap B (Alg φ ⊗[B] Alg φ) r := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Alg; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
