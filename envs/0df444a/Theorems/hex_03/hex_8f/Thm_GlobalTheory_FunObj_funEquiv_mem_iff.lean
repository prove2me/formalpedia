-- Prove2me | Theorems.hex_03.hex_8f.Thm_GlobalTheory_FunObj_funEquiv_mem_iff
-- name    : GlobalTheory.FunObj.funEquiv_mem_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:57:53.284478+00:00
-- url     : https://prove2.me/theorems/038f0515-fcdc-50de-8492-dfe3df2214ba
-- title:
--   Fun Obj: fun Equiv mem iff
-- statement:
--   The Fun Obj construction uses the fun Equiv mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L443-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L443-L457

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)

theorem GlobalTheory.FunObj.funEquiv_mem_iff {O : Type} [CommRing O] [Algebra O K] (M M' : ι → Submodule O (MP K n))
    (hle : ∀ x ∈ tensorLat O K M, x ∈ VV K σ)
    (hf : ∀ τ, ∀ f ∈ M τ, ∃ g ∈ M' τ, (genM K n).det ^ funExp (σ τ) * g = cofAct K n f)
    (hr : ∀ τ, ∀ g ∈ M' τ, ∃ f ∈ M τ, (genM K n).det ^ funExp (σ τ) * g = cofAct K n f) (F : VV K σ) :
    F.1 ∈ tensorLat O K M ↔ (funEquiv σ F).1 ∈ tensorLat O K M' := by sorry
