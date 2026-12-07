-- Prove2me | Theorems.hex_38.hex_d5.Thm_GlobalTheory_IndLineGL_MidColumn_det_leviMap
-- name    : GlobalTheory.IndLineGL.MidColumn.det_leviMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:40.713505+00:00
-- url     : https://prove2.me/theorems/38d5cedd-688a-5fcf-866d-551920091892
-- title:
--   Mid Column: det levi Map
-- statement:
--   The Mid Column construction uses the det levi Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L33-L37

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α : Type} [Fintype α] [LinearOrder α] {m m' : α → Type} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [∀ a, Fintype (m' a)] [∀ a, DecidableEq (m' a)] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

theorem GlobalTheory.IndLineGL.MidColumn.det_leviMap (τ : ∀ a, m' a ≃ m a) (l : Levi k m') (a : α) :
    Matrix.GeneralLinearGroup.det (leviMap k τ l a) = Matrix.GeneralLinearGroup.det (l a) := by sorry
