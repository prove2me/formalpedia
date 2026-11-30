-- Prove2me | Theorems.hex_32.hex_6b.Thm_GlobalTheory_SmGL_CellScalarFirst_det_scalar
-- name    : GlobalTheory.SmGL.CellScalarFirst.det_scalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:59:45.797491+00:00
-- url     : https://prove2.me/theorems/326b8999-0712-5cc8-a332-03c6f4e08b0b
-- title:
--   Cell Scalar First: det scalar
-- statement:
--   The Cell Scalar First construction uses the det scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarFirst.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarFirst.lean#L13-L15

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

theorem GlobalTheory.SmGL.CellScalarFirst.det_scalar (n : ℕ) (z : kˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) z) = z ^ n := by sorry
