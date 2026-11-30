-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.normPtExt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:09.260029+00:00
-- url     : https://prove2.me/submissions/373f34fa-f329-469c-b269-4ae430704bf2

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_e6.hex_8e.Thm_GroundTheory_PAdicHodge_TeichLift_normPt_eq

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (ρ0 : Set.Ioo (0 : ℝ) 1) :
    T.normPtExt hξ ρ0 = T.ξExt ξ ρ0 * T.normUnit hξ ρ0 := by
  rw [normPtExt, ξExt, normUnit, ← Completion.coe_mul]
  congr 1
  apply Subtype.ext
  show T.normPt hξ = algebraMap Γ T.B ξ * (algebraMap Γ T.B (T.vInv hξ) *
    IsLocalization.Away.invSelf T.π)
  rw [normPt_eq, mul_assoc]
end GroundTheory.PAdicHodge.TeichLift
