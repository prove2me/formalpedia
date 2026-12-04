-- Prove2me | Theorems.hex_09.hex_6a.Thm_GlobalTheory_FormDict_Model_j_injective
-- name    : GlobalTheory.FormDict.Model.j_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:14:41.889561+00:00
-- url     : https://prove2.me/theorems/096a8cc2-79e7-5c21-9190-0cc85f89792e
-- title:
--   Model: j injective
-- statement:
--   The Model construction uses the j injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnitaryFinitePointsToGLFiniteAdelesIsUnitary.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnitaryFinitePointsToGLFiniteAdelesIsUnitary.lean#L127-L131

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitaryFinitePointsToGLFiniteAdelesIsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.ClassTransport
open scoped TensorProduct
open GlobalTheory GlobalTheory.FormDict GlobalTheory.FormDict.Model
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation "F₀" => maximalRealSubfield L
variable {L n}

theorem GlobalTheory.FormDict.Model.j_injective (F : FinIso L n) : Function.Injective F.j := by sorry
