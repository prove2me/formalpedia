-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_zcoeff_le_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:52:41.18341+00:00
-- url     : https://prove2.me/submissions/ba74ee1e-e7f0-45d8-aba2-3c3640171847

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {X : Γ} {ρ C' : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C')
    (h : ∀ m : ℕ, ‖T.coeff X m‖ * ρ ^ (m : ℤ) ≤ C') : gaussNorm (T.zcoeff X) ρ ≤ C' := by
  refine gaussNorm_le fun k => ?_
  rcases lt_or_ge k 0 with hk | hk
  · rw [T.zcoeff_of_neg _ hk, norm_zero, zero_mul]; exact hC
  · lift k to ℕ using hk
    rw [zcoeff_natCast]; exact h k
end GroundTheory.PAdicHodge.TeichLift
