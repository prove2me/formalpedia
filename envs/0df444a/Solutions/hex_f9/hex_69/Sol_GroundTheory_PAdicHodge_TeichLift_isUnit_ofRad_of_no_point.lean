-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isUnit_ofRad_of_no_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:39:59.124306+00:00
-- url     : https://prove2.me/submissions/6a9fc393-6e30-4379-812c-1b2a2adda247

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Theorems.hex_51.hex_7a.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_ofRad_of_mult_eq_zero
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
import Theorems.hex_3e.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_mult_res
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff
import Theorems.hex_f4.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_res_injective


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
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {w : T.RobbaExt ρ0} (hw0 : w ≠ 0)
    (hw : ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
      T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) w ≠ 0) :
    IsUnit (T.ofRad ρ0 w) := by
  set ρ1 := halfRad ρ0
  have hρ1 : (ρ1 : ℝ) = (ρ0 : ℝ) / 2 := rfl
  have hw1 : T.res (halfRad_le ρ0) w ≠ 0 := fun h0 => hw0 (T.res_injective _ (h0.trans (map_zero _).symm))
  rw [← T.ofRad_res (halfRad_le ρ0)]
  refine T.isUnit_ofRad_of_mult_eq_zero hw1 fun σ hσ0 hσ1 => ?_
  rw [T.mult_res (halfRad_le ρ0) w ⟨hσ0, hσ1⟩]
  by_contra hm
  have hm1 : 1 ≤ T.mult w σ := by have := T.mult_nonneg w σ; omega
  have hσρ0 : σ < ρ0 := hσ1.trans_le (halfRad_le ρ0)
  obtain ⟨ξ, hξ, hr, y, hy⟩ := hRE ρ0 w hw0 σ hσ0 hσρ0 hm1
  have hQ : T.ptRad ξ ≤ (ρ0 : ℝ) / 2 := by rw [hr, ← hρ1]; exact hσ1.le
  exact hw ⟨ξ, hξ⟩ hQ ((T.ptEval_eq_zero_iff hξ _ w).2 ⟨y, hy⟩)
end GroundTheory.PAdicHodge.TeichLift
