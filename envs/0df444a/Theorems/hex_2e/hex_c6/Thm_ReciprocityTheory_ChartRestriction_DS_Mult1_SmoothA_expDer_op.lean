-- Prove2me | Theorems.hex_2e.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_expDer_op
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.expDer_op
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:50:06.37113+00:00
-- url     : https://prove2.me/theorems/2ec6874e-46da-51bc-90bc-de7802b2ead5
-- title:
--   Smooth A: exp Der op
-- statement:
--   The Smooth A construction uses the exp Der op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L17-L20

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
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
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.expDer_op (Y : Mat k r) (t : ℝ) :
    Filter.Tendsto (slope (fun u : ℝ => NormedSpace.exp (u • Y)) t) (nhdsWithin t {t}ᶜ)
      (nhds (Y * NormedSpace.exp (t • Y))) := by sorry
