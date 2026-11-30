-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.pair_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:10:45.015355+00:00
-- url     : https://prove2.me/submissions/12139127-c3b6-4c51-ae73-0b5bc45c326a

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_ac.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_cc_pos
import Theorems.hex_74.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_le_cc
import Theorems.hex_9d.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_gN_nonneg
import Theorems.hex_2f.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_real_key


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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (hGL : GNLower) {x t : Mat k r} (hx : x ∈ GV k r) (ht : t ∈ GV k r) (hxt : x * t ∈ GV k r)
    {a : ℝ} (ha : 0 ≤ a) :
    gN (x * t) ^ (-a) * gN x ^ (-a) ≤ (cc k r)⁻¹ ^ (-(a / 2)) * (gN t ^ (-(a / 2)) * gN x ^ (-(a / 2))) := by
  have key := ConjugateNormInequalities.real_key (hGL k r _ hxt) (hGL k r x hx) (lt_of_lt_of_le one_pos (hGL k r t ht)) cc_pos
    (by linarith : 0 ≤ a / 2) (by linarith : a / 2 ≤ a) (le_cc hx t)
  have e : a - a / 2 = a / 2 := by ring
  rw [e, Real.mul_rpow (ConjugateNormInequalities.gN_nonneg _) (inv_nonneg.2 cc_pos.le)] at key
  linarith [key, show gN t ^ (-(a / 2)) * (cc k r)⁻¹ ^ (-(a / 2)) * gN x ^ (-(a / 2)) =
    (cc k r)⁻¹ ^ (-(a / 2)) * (gN t ^ (-(a / 2)) * gN x ^ (-(a / 2))) by ring]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
