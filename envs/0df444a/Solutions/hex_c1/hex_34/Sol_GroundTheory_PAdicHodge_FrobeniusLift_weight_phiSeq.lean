-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.weight_phiSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:48:39.620808+00:00
-- url     : https://prove2.me/submissions/2b93e965-a2b3-46a1-9d6e-4c8f8b7a9c47

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_45.hex_fc.Thm_GroundTheory_PAdicHodge_FrobeniusLift_spreadSeq_q_mul
import Theorems.hex_52.hex_35.Thm_GroundTheory_PAdicHodge_FrobeniusLift_spreadSeq_of_forall_ne
import Theorems.hex_23.hex_29.Thm_GroundTheory_PAdicHodge_FrobeniusLift_phiSeq_sub_spreadSeq_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos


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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) (hf0 : f ≠ 0) (m : ℤ) :
    (‖F.phiSeq f m‖ * ρ ^ m = gaussNorm f (ρ ^ F.q) ↔
      ∃ n, ‖f n‖ * (ρ ^ F.q) ^ n = gaussNorm f (ρ ^ F.q) ∧ m = (F.q : ℤ) * n) ∧
    ‖F.phiSeq f m‖ * ρ ^ m ≤ gaussNorm f (ρ ^ F.q) := by
  have hρ : 0 < ρ := F.r₀_pos.trans_le h1
  have hρm : 0 < ρ ^ m := zpow_pos hρ m
  set G := gaussNorm f (ρ ^ F.q)
  have hG : 0 < G := gaussNorm_pos (by positivity) hf hf0
  have hδ := δ_lt_one h1 h2
  have hsub := phiSeq_sub_spreadSeq_le h1 h2 hf m
  have hsmall : ‖F.phiSeq f m - F.spreadSeq f m‖ * ρ ^ m < G := by nlinarith [δ_nonneg (F := F) hρ]
  refine ⟨⟨fun h => ?_, ?_⟩, phiSeq_weight_le h1 h2 hf m⟩
  ·
    by_contra hne
    push Not at hne
    by_cases hm : ∃ n, m = (F.q : ℤ) * n
    · obtain ⟨n, rfl⟩ := hm
      have hlt : ‖f n‖ * (ρ ^ F.q) ^ n < G := lt_of_le_of_ne (hf.le_gaussNorm n) fun h' => hne n h' rfl
      have e : (ρ ^ F.q) ^ n = ρ ^ ((F.q : ℤ) * n) := by rw [zpow_mul, zpow_natCast]
      rw [spreadSeq_q_mul] at hsmall
      have : ‖F.phiSeq f ((F.q : ℤ) * n)‖ * ρ ^ ((F.q : ℤ) * n) < G := by
        have h3 := IsUltrametricDist.norm_add_le_max (F.phiSeq f ((F.q : ℤ) * n) - F.σ (f n))
          (F.σ (f n))
        rw [sub_add_cancel, F.norm_σ] at h3
        calc ‖F.phiSeq f ((F.q : ℤ) * n)‖ * ρ ^ ((F.q : ℤ) * n)
            ≤ max ‖F.phiSeq f ((F.q : ℤ) * n) - F.σ (f n)‖ ‖f n‖ * ρ ^ ((F.q : ℤ) * n) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = max (‖F.phiSeq f ((F.q : ℤ) * n) - F.σ (f n)‖ * ρ ^ ((F.q : ℤ) * n))
                (‖f n‖ * ρ ^ ((F.q : ℤ) * n)) := max_mul_of_nonneg _ _ (by positivity)
          _ < G := max_lt hsmall (by rw [← e]; exact hlt)
      linarith
    · push Not at hm
      rw [spreadSeq_of_forall_ne f hm, sub_zero] at hsmall
      linarith
  · rintro ⟨n, hn, rfl⟩
    have e : (ρ ^ F.q) ^ n = ρ ^ ((F.q : ℤ) * n) := by rw [zpow_mul, zpow_natCast]
    rw [spreadSeq_q_mul] at hsmall
    have hsn : ‖F.σ (f n)‖ * ρ ^ ((F.q : ℤ) * n) = G := by rw [F.norm_σ, ← e, hn]
    have hlt : ‖F.phiSeq f ((F.q : ℤ) * n) - F.σ (f n)‖ < ‖F.σ (f n)‖ := by
      rw [← mul_lt_mul_iff_of_pos_right (zpow_pos hρ ((F.q : ℤ) * n)), hsn]; exact hsmall
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [sub_add_cancel, max_eq_right hlt.le] at this
    rw [this, hsn]
end GroundTheory.PAdicHodge.FrobeniusLift
