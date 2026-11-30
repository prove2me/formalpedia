-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.combo_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:11:37.357459+00:00
-- url     : https://prove2.me/submissions/d03a523b-465b-4b32-9c70-9e971d6e1ea5

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {a q r κ Gk1 Gk2 Gj1 Gj2 : ℝ} (hr : 2 < r) (ha : 1 ≤ a) (hq : 0 ≤ q)
    (hκ : 0 ≤ κ) (hk : q * Gk2 + Gk1 = κ) (hj : q * Gj2 + Gj1 = κ) :
    0 ≤ (a * Gk2 - (2 * Gj2 * r - 2 * Gj1 * (2 * Gj1)) / r ^ 2) * q + (a * Gk1 - 2 * Gj1 / r) := by
  have hr0 : 0 < r := by linarith
  have hr0' : r ≠ 0 := hr0.ne'
  have e : (a * Gk2 - (2 * Gj2 * r - 2 * Gj1 * (2 * Gj1)) / r ^ 2) * q + (a * Gk1 - 2 * Gj1 / r)
      = a * (q * Gk2 + Gk1) - 2 / r * (q * Gj2 + Gj1) + 4 * q * Gj1 ^ 2 / r ^ 2 := by
    field_simp
    ring
  rw [e, hk, hj]
  have h1 : 2 / r ≤ 1 := by
    rw [div_le_one hr0]
    linarith
  have h2 : 0 ≤ 4 * q * Gj1 ^ 2 / r ^ 2 := by positivity
  have h3 : 2 / r * κ ≤ a * κ := mul_le_mul_of_nonneg_right (le_trans h1 ha) hκ
  linarith
end ReciprocityTheory.AnForm.P
