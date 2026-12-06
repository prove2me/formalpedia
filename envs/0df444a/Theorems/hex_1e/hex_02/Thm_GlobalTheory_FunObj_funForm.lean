-- Prove2me | Theorems.hex_1e.hex_02.Thm_GlobalTheory_FunObj_funForm
-- name    : GlobalTheory.FunObj.funForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:59:37.548036+00:00
-- url     : https://prove2.me/theorems/1e0272ee-2565-59ea-9984-88bcfc6a36ca
-- title:
--   Fun Obj: fun Form
-- statement:
--   The Fun Obj construction uses the fun Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L493-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L493-L499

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
variable [NumberField K]
omit [NumberField K]

theorem GlobalTheory.FunObj.funForm : ∃ Φ : VV K σ ≃ₗ[K] VV K (fun τ => (σ τ).dual),
    (∀ F f, IsFunForm σ F f ↔ f = Φ F) ∧
    (∀ g F, Φ (rhoK σ g F) = rhoK (fun τ => (σ τ).dual) (invTrK g) (Φ F)) ∧
    ∀ [NumberField K] (F : VV K σ),
      (F.1 ∈ nabStd K σ ↔ (Φ F).1 ∈ nabStd K fun τ => (σ τ).dual) ∧
      (F.1 ∈ delStd K σ ↔ (Φ F).1 ∈ delStd K fun τ => (σ τ).dual) := by sorry
