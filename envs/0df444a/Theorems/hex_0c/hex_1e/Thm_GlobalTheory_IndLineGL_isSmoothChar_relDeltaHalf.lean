-- Prove2me | Theorems.hex_0c.hex_1e.Thm_GlobalTheory_IndLineGL_isSmoothChar_relDeltaHalf
-- name    : GlobalTheory.IndLineGL.isSmoothChar_relDeltaHalf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:08.596125+00:00
-- url     : https://prove2.me/theorems/0c1e3c49-cde4-5c1d-9af1-3617d6b7b936
-- title:
--   Ind Line GL: is Smooth Char rel Delta Half
-- statement:
--   The Ind Line GL construction uses the is Smooth Char rel Delta Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L208-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L208-L214

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.isSmoothChar_relDeltaHalf {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
    (c : α → β → Type) [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)] :
    IsSmoothChar (relDeltaHalf k c) := by sorry
