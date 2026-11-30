-- Prove2me | Theorems.hex_46.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_pd_hasFDerivAt
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.pd_hasFDerivAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:03:08.254281+00:00
-- url     : https://prove2.me/theorems/46973f03-7a8d-5d0e-b14a-7d8e6e0b84e7
-- title:
--   Smooth A: pd has FDeriv At
-- statement:
--   The Smooth A construction uses the pd has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L122-L125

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {μ : Measure (Mt k r)} {h : Mt k r → ℝ} {Mh : ℝ} {U K : Set (Mt k r)}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.pd_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : Mt k r × Mt k r → E}
    (hΨ : ContDiff ℝ ninf Ψ) (g y : Mt k r) :
    HasFDerivAt (fun g' => Ψ (g', y)) (pd Ψ (g, y)) g := by sorry
