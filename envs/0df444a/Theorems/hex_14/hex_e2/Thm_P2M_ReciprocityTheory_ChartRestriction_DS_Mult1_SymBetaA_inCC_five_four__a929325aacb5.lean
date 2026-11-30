-- Prove2me | Theorems.hex_14.hex_e2.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SymBetaA_inCC_five_four__a929325aacb5
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SymBetaA_inCC_five_four__a929325aacb5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:52.975811+00:00
-- url     : https://prove2.me/theorems/14e261f8-54ae-536f-a908-06da1ea38f88
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 Sym Beta A in CC five four  a929325aacb5: P2 M Reciprocity Theory Chart Restriction DS Mult1 Sym Beta A in CC five four  a929325aacb5
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 Sym Beta A in CC five four  a929325aacb5 construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 Sym Beta A in CC five four  a929325aacb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSymBetaA.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSymBetaA.lean#L94-L99

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_43.hex_cd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSymBetaA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymBetaA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SymBetaA_inCC_five_four__a929325aacb5 {A : ℝ} {f : Mat k r → E} (h : InCC A 5 f) : InCC A 4 f := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«SymBetaA».«inCC_five_four'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SymBetaA_inCC_five_four__a929325aacb5
