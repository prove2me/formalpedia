-- Prove2me | Theorems.hex_16.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_haar_measure_univ_lt_infinity_of_compactW
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.haar_measure_univ_lt_infinity_of_compactW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:50:04.74014+00:00
-- url     : https://prove2.me/theorems/1632e295-4ebf-59ef-bd67-a76db2081347
-- title:
--   A: haar measure univ lt infinity of compact W
-- statement:
--   The A construction uses the haar measure univ lt infinity of compact W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/HaarUp.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/HaarUp.lean#L44-L49

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.haar_measure_univ_lt_infinity_of_compactW (hCpW : CompactW) {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW : Measure (Mt k r)}
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hμ : Formalism.FourierDecayAlt.B.IsHaarOn (UWset k r z) μW) : μW Set.univ < ∞ := by sorry
