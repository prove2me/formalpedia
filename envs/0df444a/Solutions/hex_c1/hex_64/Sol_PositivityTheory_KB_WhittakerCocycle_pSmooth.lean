-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.pSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:50:36.753019+00:00
-- url     : https://prove2.me/submissions/660be34f-8f4c-4095-9e5f-f0aa03a3f0bc

import Definitions.hex_5e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_SkipSuccAbove
import Definitions.hex_bb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_Smooth
import Theorems.hex_a5.hex_37.Thm_PositivityTheory_KB_WhittakerCocycle_eta_zero
import Theorems.hex_31.hex_36.Thm_PositivityTheory_KB_WhittakerCocycle_eta_succ
import Theorems.hex_39.hex_aa.Thm_PositivityTheory_KB_WhittakerCocycle_Kf_contDiffOn
import Theorems.hex_a0.hex_53.Thm_PositivityTheory_KB_WhittakerCocycle_extDeriv_contDiffOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
variable (U : Set V) (A : Γ →* (V →L[ℝ] V)) (φ : V → ℝ)
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution (hL : PLoc U A φ) : PSmooth U A φ := by
  intro H k c j σ
  have key : ∀ (i : ℕ) (τ : ℕ → Γ), ContDiffOn ℝ (⊤ : ℕ∞) (eta A φ c i τ) U := by
    intro i
    induction i with
    | zero =>
      intro τ
      rw [eta_zero]
      exact contDiffOn_const
    | succ i ih =>
      intro τ
      rw [eta_succ]
      exact extDeriv_contDiffOn U A φ H (Kf_contDiffOn U A φ hL H _ ih τ)
  exact ⟨key j σ, Kf_contDiffOn U A φ hL H _ (key j) σ⟩
end PositivityTheory.KB.WhittakerCocycle
