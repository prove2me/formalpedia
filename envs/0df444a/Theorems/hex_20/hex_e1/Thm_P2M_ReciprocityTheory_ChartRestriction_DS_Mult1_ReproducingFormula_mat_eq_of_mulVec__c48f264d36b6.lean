-- Prove2me | Theorems.hex_20.hex_e1.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_mat_eq_of_mulVec__c48f264d36b6
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_mat_eq_of_mulVec__c48f264d36b6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:02.918577+00:00
-- url     : https://prove2.me/theorems/20e1e110-3ed3-583f-8690-d9fd145786c0
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 Reproducing Formula mat eq of mul Vec  c48f264d36b6: P2 M Reciprocity Theory Chart Restriction DS Mult1 Reproducing Formula mat eq of mul Vec  c48f26
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 Reproducing Formula mat eq of mul Vec  c48f264d36b6 construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 Reproducing Formula mat eq of mul Vec  c48f264d36b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L82-L84

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r : ℕ)

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_mat_eq_of_mulVec__c48f264d36b6 {A B : Mat k r} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«ReproducingFormula».«mat_eq_of_mulVec'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_mat_eq_of_mulVec__c48f264d36b6
