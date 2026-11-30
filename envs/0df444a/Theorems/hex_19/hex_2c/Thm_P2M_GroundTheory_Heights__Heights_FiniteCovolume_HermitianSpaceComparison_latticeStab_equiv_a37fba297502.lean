-- Prove2me | Theorems.hex_19.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latticeStab_equiv_a37fba297502
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latticeStab_equiv_a37fba297502
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:42.484057+00:00
-- url     : https://prove2.me/theorems/192c8b3f-6de3-5d36-9e29-0ea54b94c292
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison lattice Stab equiv a37fba297502: P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison lattice S
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison lattice Stab equiv a37fba297502 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison lattice Stab equiv a37fba297502 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L430-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L430-L433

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latticeStab_equiv_a37fba297502 (L : Submodule (𝓞 E) (Fin N → E)) (γ : h.unitaryGroup) :
    γ ∈ latticeStab h (latOf v L) ↔ unitaryEquiv h v γ ∈ IndefiniteRowSideFullHecke.FiniteCovolume.stab (divisionPairOfAdelicFormsFaceColumnsData h v) L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«latticeStab».«equiv» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latticeStab_equiv_a37fba297502
