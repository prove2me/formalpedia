-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ns_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:21.940646+00:00
-- url     : https://prove2.me/submissions/c6f052fe-0e8d-4115-ae7e-136753aafd71

import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
import Definitions.hex_75.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NHeisInt
import Definitions.hex_51.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntStep
import Theorems.hex_ed.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_sq_rpow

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
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution {a g S t b d : ℝ} (ha : 1 ≤ a) (hg : 0 ≤ g) (hS : 0 ≤ S) (ht : 0 ≤ t)
    (hle : a ^ 2 + S + t ≤ g ^ 2) (hd : 0 ≤ d) (hdb : d ≤ b) :
    g ^ (-b) ≤ (1 + S + t) ^ (-(d / 2)) * a ^ (-(b - d)) := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : 1 + S + t ≤ g ^ 2 := by nlinarith
  have h2 : a ^ 2 ≤ g ^ 2 := by linarith
  have hp : 0 < 1 + S + t := by linarith
  have hp2 : 0 < a ^ 2 := by positivity
  have hg2 : 0 < g ^ 2 := lt_of_lt_of_le hp h1
  have e1 : g ^ (-b) = (g ^ 2) ^ (-(d / 2)) * (g ^ 2) ^ (-((b - d) / 2)) := by
    rw [← Real.rpow_add hg2, ns_sq_rpow hg]
    congr 1; ring
  have e2 : a ^ (-(b - d)) = (a ^ 2) ^ (-((b - d) / 2)) := by
    rw [ns_sq_rpow ha0]; congr 1; ring
  rw [e1, e2]
  have i1 : (g ^ 2) ^ (-(d / 2)) ≤ (1 + S + t) ^ (-(d / 2)) :=
    Real.rpow_le_rpow_of_nonpos hp h1 (by linarith)
  have i2 : (g ^ 2) ^ (-((b - d) / 2)) ≤ (a ^ 2) ^ (-((b - d) / 2)) :=
    Real.rpow_le_rpow_of_nonpos hp2 h2 (by linarith)
  exact mul_le_mul i1 i2 (by positivity) (by positivity)
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
