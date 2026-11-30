-- Prove2me | Theorems.hex_2d.hex_52.Thm_GlobalTheory_SmGL_CellScalarFirst_indSpace_law
-- name    : GlobalTheory.SmGL.CellScalarFirst.indSpace_law
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:59:46.451659+00:00
-- url     : https://prove2.me/theorems/2d5228ab-a4f8-5638-9fca-4e049d3ad56e
-- title:
--   Cell Scalar First: ind Space law
-- statement:
--   The Cell Scalar First construction uses the ind Space law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarFirst.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarFirst.lean#L32-L34

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarFirst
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
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.CellScalarFirst
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.CellScalarFirst.indSpace_law {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] (H : Subgroup G)
    (σ : Representation ℂ H W) (F : indSpace H σ) (h : H) (x : G) : F.1 (h * x) = σ h (F.1 x) := by sorry
