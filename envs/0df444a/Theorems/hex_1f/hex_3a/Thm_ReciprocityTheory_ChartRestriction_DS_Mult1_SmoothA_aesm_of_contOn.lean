-- Prove2me | Theorems.hex_1f.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_aesm_of_contOn
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.aesm_of_contOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:03:03.65898+00:00
-- url     : https://prove2.me/theorems/1f3afc5b-116c-57a0-bec9-a84d2c8fff62
-- title:
--   Smooth A: aesm of cont On
-- statement:
--   The Smooth A construction uses the aesm of cont On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L258-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L258-L265

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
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
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable {μ : Measure (Mt k r)}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.aesm_of_contOn {E : Type*} [NormedAddCommGroup E] (hμ : μ (GV k r)ᶜ = 0) {f : Mat k r → E}
    (hf : ContinuousOn f (GV k r)) : AEStronglyMeasurable (fun x : Mt k r => f (Matrix.of x)) μ := by sorry
