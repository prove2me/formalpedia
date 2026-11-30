-- Prove2me | Theorems.hex_24.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_isIntegralOn_latOf_iff_5d46bcd2e769
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_isIntegralOn_latOf_iff_5d46bcd2e769
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:48.937806+00:00
-- url     : https://prove2.me/theorems/24b64178-4a06-59c3-b497-1d02c84632fe
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison is Integral On lat Of iff 5d46bcd2e769: P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison is
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison is Integral On lat Of iff 5d46bcd2e769 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison is Integral On lat Of iff 5d46bcd2e769 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L348-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L348-L358

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
variable {h v}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_isIntegralOn_latOf_iff_5d46bcd2e769 (L : Submodule (𝓞 E) (Fin N → E)) :
    IsIntegralOn h (latOf v L) ↔ ∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ ((divisionPairOfAdelicFormsFaceColumnsData h v).h x y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«isIntegralOn_latOf_iff» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_isIntegralOn_latOf_iff_5d46bcd2e769
