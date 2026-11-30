-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.translate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:05:53.693059+00:00
-- url     : https://prove2.me/submissions/db7ddbaf-649c-438c-b17e-72f8253a9883

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
theorem _root_.solution {A : Subalgebra R (T → R)} (hA : IsHopfOrder A) {f : T → R} (hf : f ∈ A) (t : T) :
    (fun x => f (t * x)) ∈ A := by
  have key : ∀ g ∈ prodSpan A, (fun x => g (t, x)) ∈ A := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact A.smul_mem hb (a t)
    | zero => exact A.zero_mem
    | add g g' _ _ h h' => exact A.add_mem h h'
    | smul c g _ h => exact A.smul_mem h c
  exact key _ (hA.comul f hf)
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
