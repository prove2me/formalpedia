-- Prove2me | Theorems.hex_17.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_mem_dotDual_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.mem_dotDual_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:19:55.760292+00:00
-- url     : https://prove2.me/theorems/17a37c31-b2ef-57b6-aa29-d7ca21d6b6c9
-- title:
--   Fun Alg: mem dot Dual iff
-- statement:
--   The Fun Alg construction uses the mem dot Dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L258-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L258-L260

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
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]
  [AddCommGroup W] {A : Subalgebra R (T → R)} {L : Type} [AddCommGroup L] [Module R L] {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.mem_dotDual_iff (Λ : AddSubgroup (Fin r → Ω)) (m : Fin r → Ω) :
    m ∈ dotDual R Λ ↔ ∀ l ∈ Λ, l ⬝ᵥ m ∈ R := by sorry
