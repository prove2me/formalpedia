-- Prove2me | solution 1 for GlobalTheory.IsGenerated.pow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:53:51.631514+00:00
-- url     : https://prove2.me/submissions/498a7804-dd76-41c9-9557-5739f9881e88

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_isGenerated_of_finite
import Theorems.hex_50.hex_54.Thm_GlobalTheory_nonzeroLocus_secMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
namespace IsGenerated
theorem _root_.solution {m n : ℕ} (hm : IsGenerated (lbPow L m)) (hn : IsGenerated (lbPow L n)) :
    IsGenerated (lbPow L (m + n)) := by
  obtain ⟨a, s, hs⟩ := hm
  obtain ⟨b, t, ht⟩ := hn
  refine isGenerated_of_finite (fun p : Fin a × Fin b => secMul (s p.1) (t p.2)) (top_le_iff.1 fun y _ => ?_)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ y))
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (ht.ge (Set.mem_univ y))
  exact Opens.mem_iSup.2 ⟨(i, j), (nonzeroLocus_secMul (s i) (t j)).ge ⟨hi, hj⟩⟩
end IsGenerated
end GlobalTheory
