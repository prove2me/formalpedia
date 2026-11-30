-- Prove2me | Theorems.hex_45.hex_22.Thm_GlobalTheory_ScalLeft_scalar_comm
-- name    : GlobalTheory.ScalLeft.scalar_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:41.020293+00:00
-- url     : https://prove2.me/theorems/4522e52b-62c4-5731-aa91-bc229bd8775b
-- title:
--   Scal Left: scalar comm
-- statement:
--   The Scal Left construction uses the scalar comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L122-L127

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype α]

theorem GlobalTheory.ScalLeft.scalar_comm (t : α → kˣ) (y : Levi k m) :
    y * (fun i => GeneralLinearGroup.scalar (m i) (t i) : Levi k m) =
      (fun i => GeneralLinearGroup.scalar (m i) (t i) : Levi k m) * y := by sorry
