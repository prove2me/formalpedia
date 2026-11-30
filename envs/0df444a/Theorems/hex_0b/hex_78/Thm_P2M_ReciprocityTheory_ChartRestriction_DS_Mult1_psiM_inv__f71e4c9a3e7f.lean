-- Prove2me | Theorems.hex_0b.hex_78.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_inv__f71e4c9a3e7f
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_inv__f71e4c9a3e7f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:15.719002+00:00
-- url     : https://prove2.me/theorems/0b78f0da-612f-584e-9d60-2ea7e05fb967
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 psi M inv  f71e4c9a3e7f: P2 M Reciprocity Theory Chart Restriction DS Mult1 psi M inv  f71e4c9a3e7f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 psi M inv  f71e4c9a3e7f construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 psi M inv  f71e4c9a3e7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoG.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoG.lean#L16-L17

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Definitions.hex_91.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroup
import Definitions.hex_4e.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDicho
import Definitions.hex_51.hex_a9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_inv__f71e4c9a3e7f {k r : ℕ} (u : Formalism.REAL.UJ (epsG k r)) : psiM k r u⁻¹ = (psiM k r u)⁻¹ := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«psiM_inv'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_inv__f71e4c9a3e7f
