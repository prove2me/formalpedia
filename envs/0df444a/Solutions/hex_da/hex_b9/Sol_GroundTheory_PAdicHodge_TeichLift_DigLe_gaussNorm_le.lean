-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.DigLe.gaussNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:13:06.734188+00:00
-- url     : https://prove2.me/submissions/7dcdcc7e-5e3a-4549-a153-5e03caa2280e

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_1e.hex_79.Thm_GroundTheory_PAdicHodge_TeichLift_zcoeff_weight_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
namespace DigLe
theorem _root_.solution {x : Γ} {Θ : ℝ} (hx : T.DigLe x Θ) (hΘ : 0 ≤ Θ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : gaussNorm (T.zcoeff x) r ≤ Θ :=
  ciSup_le fun j => T.zcoeff_weight_le hΘ (fun n =>
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0.le hr1.le)).trans (hx n)) j
end DigLe
end GroundTheory.PAdicHodge.TeichLift
