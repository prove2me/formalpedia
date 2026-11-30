-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_fwd_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:11:23.726489+00:00
-- url     : https://prove2.me/submissions/f78169f2-ed9a-4107-aedf-5f0a8aa62932

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_b9.hex_34.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_invSelf_pow
import Theorems.hex_bd.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_exists_pow_eq_radius
import Theorems.hex_6c.hex_5f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_one_le_q
import Theorems.hex_35.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_convergesAt_toB_iterate_of_forall
import Theorems.hex_c7.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_coeffB_toB
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (c : ℕ) {z : T.B}
    (hz : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB z) ρ) (k : ℕ) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB ((F.fwd c)^[k] z)) ρ ∧
      gaussNorm (T.coeffB ((F.fwd c)^[k] z)) ρ =
        ρ ^ (-((c * k : ℕ) : ℤ)) * gaussNorm (T.coeffB ((⇑F.toB)^[k] z)) ρ := by
  induction k with
  | zero => intro ρ hρ0 hρ1; simpa using hz ρ hρ0 hρ1
  | succ k ih =>
    intro ρ hρ0 hρ1
    obtain ⟨σ, hσ0, hσ1, rfl⟩ := exists_pow_eq_radius F.one_le_q hρ0 hρ1
    obtain ⟨ih1, ih2⟩ := ih σ hσ0 hσ1
    have hq0 : 0 < σ ^ p ^ F.a := pow_pos hσ0 _
    have hq1 : σ ^ p ^ F.a < 1 := pow_lt_one₀ hσ0.le hσ1 F.q_pos.ne'
    have htw := (F.convergesAt_coeffB_toB_iff hσ0 hσ1 _).2 ih1
    obtain ⟨hi1, hi2⟩ := T.gaussNorm_invSelf_pow c hq0
    obtain ⟨hm1, hm2⟩ := T.convergesAt_coeffB_mul hq0 hq1 hi1 htw
    have hzk := F.convergesAt_toB_iterate_of_forall hz k σ hσ0 hσ1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hm1, ?_⟩
    change gaussNorm (T.coeffB (IsLocalization.Away.invSelf T.π ^ c * F.toB _)) _ = _
    rw [hm2, hi2, F.gaussNorm_coeffB_toB hσ0 hσ1 ih1, ih2, mul_pow,
      ← F.gaussNorm_coeffB_toB hσ0 hσ1 hzk, ← mul_assoc]
    congr 1
    rw [← zpow_natCast σ (p ^ F.a), ← zpow_mul, ← zpow_natCast (σ ^ (-((c * k : ℕ) : ℤ))),
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ hσ0.ne']
    congr 1
    push_cast; ring
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
