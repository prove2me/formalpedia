-- Prove2me | solution 1 for GlobalTheory.SiegTwo.exists_finsupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:19:38.977792+00:00
-- url     : https://prove2.me/submissions/c7b55c49-f356-4755-ac69-c0c40f59c09f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_QFam_HasQ_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution {s : ℤ} {x : ℂ × ℂ} (hx : x ∈ jets M A v s) :
    ∃ θ : ℤ →₀ ℤ, (∀ k, θ k ≠ 0 → (M : ℤ) ∣ s - A * k) ∧ x.1 = θ.sum (fun k n => (n : ℂ) * v ^ k) ∧
      x.2 = θ.sum (fun k n => ((k * n : ℤ) : ℂ) * v ^ k) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨Finsupp.single k 1, fun l hl => ?_, by simp, by simp⟩
    rwa [(Finsupp.single_apply_ne_zero.1 hl).1]
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | add y y' _ _ h1 h2 =>
    obtain ⟨θ, a1, a2, a3⟩ := h1
    obtain ⟨θ', b1, b2, b3⟩ := h2
    refine ⟨θ + θ', fun k hk => ?_, ?_, ?_⟩
    · by_cases h : θ k = 0
      · exact b1 k (by simpa [h] using hk)
      · exact a1 k h
    · rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), Prod.fst_add, a2, b2]
    · rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), Prod.snd_add, a3, b3]
  | neg y _ h1 =>
    obtain ⟨θ, a1, a2, a3⟩ := h1
    refine ⟨-θ, fun k hk => a1 k (by simpa using hk), ?_, ?_⟩
    · rw [Finsupp.sum_neg_index (by simp), Prod.fst_neg, a2]; simp [Finsupp.sum]
    · rw [Finsupp.sum_neg_index (by simp), Prod.snd_neg, a3]; simp [Finsupp.sum]
end GlobalTheory.SiegTwo
