-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.norm_pow_sub_pow_le_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:18:42.417482+00:00
-- url     : https://prove2.me/submissions/e0ab68c7-6491-4f63-8eb0-95952275a0ab

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_e4.hex_8e.Thm_CrystallineSemistableComparison_Pb_G3_norm_le_one_integer
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (x y : OC l) :
    ‖((x ^ l - y ^ l : OC l) : ℂ_[l])‖ ≤ max (‖((x - y : OC l) : ℂ_[l])‖ ^ l) ‖(l : ℂ_[l])‖ := by
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq (Fact.out : l.Prime) y (x - y)
  rw [add_sub_cancel] at ht
  have e : x ^ l - y ^ l = (x - y) ^ l + (l : OC l) * y * (x - y) * t := by
    linear_combination ht
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [show (((x - y) ^ l : OC l) : ℂ_[l]) = ((x - y : OC l) : ℂ_[l]) ^ l from rfl, norm_pow]
  · have h1 : (((l : OC l) * y * (x - y) * t : OC l) : ℂ_[l]) =
        (l : ℂ_[l]) * ((y : OC l) : ℂ_[l]) * ((x - y : OC l) : ℂ_[l]) * ((t : OC l) : ℂ_[l]) := by
      push_cast; rfl
    rw [h1, norm_mul, norm_mul, norm_mul]
    have := norm_le_one_integer y
    have := norm_le_one_integer (x - y)
    have := norm_le_one_integer t
    have h0 : 0 ≤ ‖(l : ℂ_[l])‖ := norm_nonneg _
    calc ‖(l : ℂ_[l])‖ * ‖((y : OC l) : ℂ_[l])‖ * ‖((x - y : OC l) : ℂ_[l])‖ * ‖((t : OC l) : ℂ_[l])‖
        ≤ ‖(l : ℂ_[l])‖ * 1 * 1 * 1 := by gcongr
      _ = ‖(l : ℂ_[l])‖ := by ring
end CrystallineSemistableComparison.Pb.G3
