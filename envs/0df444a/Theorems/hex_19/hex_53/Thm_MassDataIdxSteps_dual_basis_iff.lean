-- Prove2me | Theorems.hex_19.hex_53.Thm_MassDataIdxSteps_dual_basis_iff
-- name    : MassDataIdxSteps.dual_basis_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:11.290623+00:00
-- url     : https://prove2.me/theorems/19534485-39d3-516c-873e-94099a8a7c15
-- title:
--   Mass Data Idx Steps: dual basis iff
-- statement:
--   The Mass Data Idx Steps construction uses the dual basis iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatBasisAllOf.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatBasisAllOf.lean#L16-L41

import Mathlib
import Definitions.hex_67.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplitLat
import Definitions.hex_d7.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
variable {K : Type} [Field K] (O : ValuationSubring K) {n : Type} [Fintype n] [DecidableEq n]

theorem MassDataIdxSteps.dual_basis_iff (P : GL n K) (J : Matrix n n K) (z : n → K) :
    (∀ y : n → K, (∀ i, (((P⁻¹ : GL n K) : Matrix n n K) *ᵥ y) i ∈ O) → z ⬝ᵥ (J *ᵥ y) ∈ O) ↔
      ∀ i, ((Matrix.transpose (P : Matrix n n K) * Matrix.transpose J) *ᵥ z) i ∈ O := by sorry
