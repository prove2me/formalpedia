-- Prove2me | solution 1 for RoughSurfaceScattering.mop_bounded_inverse
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:49:16.348184+00:00
-- url     : https://prove2.me/submissions/da7d82f9-47a7-4109-a7b1-e406cef340b6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_dc.hex_cd.Thm_RoughSurfaceScattering_mop_bounded_inverse_holder

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) :
    ∃ C : ℝ, ∀ g1 g2 : ℝ → ℂ, IsBC1AlphaGam f α g1 → IsBC0AlphaGam f α g2 →
      ∃ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ ∧ IsBC0AlphaGam f α ψ ∧
        Mop f kp km μ hm hp φ ψ = (g1, g2) ∧
        supNormGam φ + supNormGam ψ ≤ C * (holderNorm1 f α g1 + holderNorm0 f α g2) := by
  obtain ⟨C, hC⟩ := mop_bounded_inverse_holder f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
  refine ⟨C, fun g1 g2 hg1 hg2 => ?_⟩
  obtain ⟨φ, ψ, hφ, hψ, hM, hb⟩ := hC g1 g2 hg1 hg2
  refine ⟨φ, ψ, hφ, hψ, hM, le_trans ?_ hb⟩
  have h0 : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ → E), supNormGam g ≤ holderNorm0 f α g := by
    intro E _ g
    exact le_add_of_nonneg_right
      (Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have h1 : supNormGam φ ≤ holderNorm1 f α φ := by
    have hs : 0 ≤ supNormGam (surfGrad f φ) := Real.iSup_nonneg fun _ => norm_nonneg _
    exact le_add_of_nonneg_right (le_trans hs (h0 _))
  exact add_le_add h1 (h0 ψ)
