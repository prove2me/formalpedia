-- Prove2me | solution 1 for GlobalTheory.CurveCompletion.pow_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:50:49.435846+00:00
-- url     : https://prove2.me/submissions/d753adb9-00c5-4812-b8aa-be4eb726cee6

import Mathlib
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsBis
import Definitions.hex_6b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Target
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowLeSpanPowSup
import Definitions.hex_06.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbedding
import Theorems.hex_22.hex_a9.Thm_GlobalTheory_AlgebraicIntegerNormBound_main
import Theorems.hex_70.hex_d7.Thm_GlobalTheory_IntegralNormBound_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CurveCompletion
variable {A : Type} [CommRing A] [IsDedekindDomain A]
namespace GlobalTheory.CurveCompletion
theorem _root_.solution {Q : Ideal A} [Q.IsPrime] (hQ : Q ≠ ⊥) {π : A} (hπ : π ∈ Q)
    (hπ2 : π ∉ Q ^ 2) (m : ℕ) : π ^ m ∉ Q ^ (m + 1) := by
  first
  | exact @_root_.GlobalTheory.AlgebraicIntegerNormBound.main
  | exact _root_.GlobalTheory.AlgebraicIntegerNormBound.main
  | (apply _root_.GlobalTheory.AlgebraicIntegerNormBound.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.AlgebraicIntegerNormBound.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.AlgebraicIntegerNormBound.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.AlgebraicIntegerNormBound.main ..)
end GlobalTheory.CurveCompletion
