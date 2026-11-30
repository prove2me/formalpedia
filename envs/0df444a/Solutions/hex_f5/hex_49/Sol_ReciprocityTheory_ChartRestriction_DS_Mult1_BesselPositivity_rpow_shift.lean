-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.rpow_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:10:59.240605+00:00
-- url     : https://prove2.me/submissions/92d44e8e-afdb-457c-bafd-937620c1d4ab

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_ac.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_cc_pos
import Theorems.hex_74.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_le_cc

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
theorem _root_.solution (hGL : GNLower) {x t : Mat k r} (hx : x ∈ GV k r) (ht : t ∈ GV k r) {e : ℝ} (he : 0 ≤ e) :
    gN (x * t) ^ (-e) ≤ (cc k r * gN x) ^ e * gN t ^ (-e) := by
  have ht1 := hGL k r t ht
  have hx1 := hGL k r x hx
  have hle := le_cc hx t
  have hpos : 0 < cc k r * gN x := mul_pos cc_pos (by linarith)
  have h1 : gN t / (cc k r * gN x) ≤ gN (x * t) := by
    rw [div_le_iff₀ hpos]
    linarith [show cc k r * (gN x * gN (x * t)) = gN (x * t) * (cc k r * gN x) by ring]
  have h2 := Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) hpos) h1 (by linarith : -e ≤ 0)
  rw [Real.div_rpow (by linarith) hpos.le, Real.rpow_neg hpos.le, div_inv_eq_mul] at h2
  linarith [mul_comm (gN t ^ (-e)) ((cc k r * gN x) ^ e)]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
