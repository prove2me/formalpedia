-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.RatFE.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:11.931876+00:00
-- url     : https://prove2.me/submissions/3edda130-2ea5-4bed-b35c-376c04d5161c

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
import Theorems.hex_ce.hex_ee.Thm_GroundTheory_Automorphic_GodementJacquet_exists_denom_ne_zero_right
import Theorems.hex_5e.hex_07.Thm_GroundTheory_Automorphic_GodementJacquet_exists_denom_ne_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open GroundTheory.Automorphic.GodementJacquet.RatFE
variable {γ γ' γ₁ γ₂ : RatFunc ℂ} {a b a₁ a₂ b₁ b₂ : ℂ → ℂ}
namespace GroundTheory.Automorphic.GodementJacquet.RatFE
theorem _root_.solution (h₁ : RatFE F γ₁ a₁ b₁) (h₂ : RatFE F γ₂ a₂ b₂) :
    RatFE F (γ₁ * γ₂) (fun s => a₁ s * a₂ s) (fun s => b₁ s * b₂ s) := by
  obtain ⟨R₁, s₁, ha₁, hb₁⟩ := h₁
  obtain ⟨R₂, s₂, ha₂, hb₂⟩ := h₂
  obtain ⟨t₁, ht₁⟩ := exists_denom_ne_zero_right (F := F) R₁
  obtain ⟨t₂, ht₂⟩ := exists_denom_ne_zero_right (F := F) R₂
  obtain ⟨u₁, hu₁⟩ := exists_denom_ne_zero_left (F := F) (γ₁ * R₁)
  obtain ⟨u₂, hu₂⟩ := exists_denom_ne_zero_left (F := F) (γ₂ * R₂)
  set M := max (max s₁ s₂) (max (max t₁ t₂) (max u₁ u₂)) with hM
  have hs₁ : s₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs₂ : s₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht₁' : t₁ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have ht₂' : t₂ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hu₁' : u₁ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hu₂' : u₂ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨R₁ * R₂, M, fun s hs => ?_, fun s hs => ?_⟩
  · show a₁ s * a₂ s = _
    rw [ha₁ s (by linarith), ha₂ s (by linarith),
      RatFunc.eval_mul (hx := ht₁ s (by linarith)) (hy := ht₂ s (by linarith))]
  · show b₁ s * b₂ s = _
    rw [hb₁ s (by linarith), hb₂ s (by linarith),
      show γ₁ * γ₂ * (R₁ * R₂) = (γ₁ * R₁) * (γ₂ * R₂) by ring,
      RatFunc.eval_mul (hx := hu₁ s (by linarith)) (hy := hu₂ s (by linarith))]
end GroundTheory.Automorphic.GodementJacquet.RatFE
