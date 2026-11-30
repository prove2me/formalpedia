-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Dblock.AmiBc.leftComm_lTensor_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:17.064567+00:00
-- url     : https://prove2.me/submissions/874440e6-52a9-426d-9f85-ad48ec43b4e7

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_a3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftCommLTensorNatural

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.AmiBc
namespace GlobalTheory.CompanionTheory.Dblock.AmiBc
theorem _root_.solution {A B C M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup C] [Module A C] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (d : M →ₗ[A] N) (c : C) (w : B ⊗[A] M) :
    (d.lTensor C).lTensor B (TensorProduct.leftComm A C B M (c ⊗ₜ[A] w)) =
      TensorProduct.leftComm A C B N (c ⊗ₜ[A] (d.lTensor B w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => simp [TensorProduct.leftComm_tmul]
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add, hx, hy]
end GlobalTheory.CompanionTheory.Dblock.AmiBc
