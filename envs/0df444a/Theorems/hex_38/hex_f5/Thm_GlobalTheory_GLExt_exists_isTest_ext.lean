-- Prove2me | Theorems.hex_38.hex_f5.Thm_GlobalTheory_GLExt_exists_isTest_ext
-- name    : GlobalTheory.GLExt.exists_isTest_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:59:38.204175+00:00
-- url     : https://prove2.me/theorems/38f58c8f-0d52-555c-a78b-dc1d97bab26e
-- title:
--   GLExt: exists is Test ext
-- statement:
--   The GLExt construction uses the exists is Test ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionLieAlgebraPullbackDet.lean#L123-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionLieAlgebraPullbackDet.lean#L123-L136

import Mathlib
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_a5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionLieAlgebraPullbackDet
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_HCA_glH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
open scoped ContDiff Topology
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open GlobalTheory GlobalTheory.GLExt
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.GLExt.exists_isTest_ext : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ α : glG E a → ℂ,
    (glH E a).IsSmoothFun α → HasCompactSupport α → ∃ β : Lie E a → ℂ, GlobalTheory.CuspQuot.IsTest (invSet E a) β ∧
      ∀ y : glG E a, β (toL y.1.val) = ((|LinearMap.det ((lmul (toL y.1.val) : Lie E a →L[ℝ] Lie E a) :
        Lie E a →ₗ[ℝ] Lie E a)|⁻¹ : ℝ) : ℂ) * α y := by sorry
