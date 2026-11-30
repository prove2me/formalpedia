-- Prove2me | solution 1 for GlobalTheory.PDiv.mem_ker_cobOne_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T03:18:47.868102+00:00
-- url     : https://prove2.me/submissions/7667d164-43b8-45db-b86c-807ffd51b712

import Mathlib
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionCartierDualTangentBijective
import Theorems.hex_0a.hex_63.Thm_GlobalTheory_CartierDual_isPrimitiveElem_iff_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.PDiv
namespace GlobalTheory.PDiv
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] [Bialgebra R A]
    [Module.Finite R A] [Module.Projective R A] {a : A}
    (h : ∀ φ ψ : CartierDual R A, (φ * ψ) a = φ 1 * ψ a + ψ 1 * φ a) :
    a ∈ LinearMap.ker (cobOne R A) := by
  have hp : IsPrimitiveElem R a := (CartierDual.isPrimitiveElem_iff_mul a).2 h
  rw [LinearMap.mem_ker, cobOne_apply, sub_sub, sub_eq_zero]
  exact hp
end GlobalTheory.PDiv
