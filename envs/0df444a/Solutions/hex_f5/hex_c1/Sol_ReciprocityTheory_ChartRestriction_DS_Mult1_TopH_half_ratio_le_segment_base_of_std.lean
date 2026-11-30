-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.half_ratio_le_segment_base_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:20:19.099508+00:00
-- url     : https://prove2.me/submissions/d84fa291-2dea-4ec6-b428-588d2554b127

import Definitions.hex_db.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MinorsOnOfDD
import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Theorems.hex_e4.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_nR_ge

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
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (hk : 1 ≤ k) {a : ℝ} (ha : aM k r ≤ a) : AB k r ≤ a - AG k r - 1 := by
  have hn := nR_ge (r := r) hk
  have e : nR k r = 2 * (r : ℝ) + k + 1 := by unfold nR; push_cast; ring
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 2 * ((k : ℝ) + r) * ((r : ℝ) + 1) + 1 ≤ nR k r ^ 2 := by rw [e]; nlinarith
  have h2 : 2 * nR k r ^ 2 + 1 ≤ 4 * nR k r ^ 3 := by nlinarith
  unfold AB AG; unfold aM at ha
  linarith
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
