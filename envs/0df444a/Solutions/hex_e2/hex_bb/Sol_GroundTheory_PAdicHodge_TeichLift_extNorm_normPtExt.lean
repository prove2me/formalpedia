-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_normPtExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:40.18213+00:00
-- url     : https://prove2.me/submissions/3798b26d-15d7-47b9-bf83-9910f50bf072

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_ce.hex_19.Thm_GroundTheory_PAdicHodge_TeichLift_normPtExt_eq
import Theorems.hex_01.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ptExt
import Theorems.hex_02.hex_13.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_normUnit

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
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 ρ (T.normPtExt hξ ρ0) = max 1 (T.ptRad ξ / ρ) := by
  rw [normPtExt_eq, extNorm_mul, T.extNorm_ptExt hξ, T.extNorm_normUnit hξ]
  have hρ0 := rad_pos ρ0 ρ
  rw [← div_eq_mul_inv, ← max_div_div_right hρ0.le, div_self hρ0.ne', max_comm]
end GroundTheory.PAdicHodge.TeichLift
