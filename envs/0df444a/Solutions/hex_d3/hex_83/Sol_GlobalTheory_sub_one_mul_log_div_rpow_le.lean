-- Prove2me | solution 1 for GlobalTheory.sub_one_mul_log_div_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:54:31.218263+00:00
-- url     : https://prove2.me/submissions/7d4d753a-3d81-4a68-8590-c1364ae4b309

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_51.hex_0c.Def_Formalism_DirichletDensity_DirichletDensityProofs_APLogDensity
import Definitions.hex_ee.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotSummableInvPrimesCongrNegOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (n : ℕ) (hn : 1 < n) {x : ℝ} (hx : 1 < x) :
    (x - 1) * (Real.log n / (n : ℝ) ^ x) ≤ 1 / n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
  have e : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * n := by
    rw [Real.rpow_sub_one hp.ne' x]; field_simp
  have hq : 0 < (n : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hp _
  have hl : (x - 1) * Real.log n ≤ (n : ℝ) ^ (x - 1) := by
    rw [Real.rpow_def_of_pos hp]
    have := Real.add_one_le_exp (Real.log n * (x - 1))
    nlinarith [this]
  have hrw : (x - 1) * (Real.log n / (n : ℝ) ^ x) =
      ((x - 1) * Real.log n / (n : ℝ) ^ (x - 1)) * (1 / n) := by
    rw [e]; field_simp
  rw [hrw]
  refine mul_le_of_le_one_left (by positivity) ((div_le_one hq).2 hl)
end GlobalTheory
