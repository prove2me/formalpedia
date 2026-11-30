-- Prove2me | Theorems.hex_28.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_sfa_gN_mul_le
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.sfa_gN_mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:50:33.702169+00:00
-- url     : https://prove2.me/theorems/289d0177-33f1-5ab0-a24d-423924134731
-- title:
--   A: sfa g N mul le
-- statement:
--   The A construction uses the sfa g N mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L23-L25

import Definitions.hex_31.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntAtZero
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
import Definitions.hex_11.hex_a7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_SIntFinA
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
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.sfa_gN_mul_le {k r : ℕ} (A B : Mat k r) : gN (A * B) ≤ gN A * gN B := by sorry
