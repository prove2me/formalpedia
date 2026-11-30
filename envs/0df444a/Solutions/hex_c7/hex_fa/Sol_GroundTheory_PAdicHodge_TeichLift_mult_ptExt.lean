-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mult_ptExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:29:10.40898+00:00
-- url     : https://prove2.me/submissions/340b959d-a461-4762-9da6-cb6683256bcb

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_98.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_idx_ptExt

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
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : ℝ} (hσ : 0 < σ ∧ σ < ρ0) :
    T.mult (T.ξExt ξ ρ0) σ = if σ = T.ptRad ξ then 1 else 0 := by
  obtain ⟨h1, h2⟩ := T.idx_ptExt hξ hσ
  rw [mult, h1, h2]
  rcases lt_trichotomy σ (T.ptRad ξ) with hlt | heq | hgt
  · rw [if_pos hlt.le, if_pos hlt, if_neg hlt.ne]; rfl
  · rw [if_pos heq.le, if_neg (lt_irrefl _ ∘ (heq ▸ ·)), if_pos heq]; rfl
  · rw [if_neg (not_le.2 hgt), if_neg (not_lt.2 hgt.le), if_neg hgt.ne']; rfl
end GroundTheory.PAdicHodge.TeichLift
