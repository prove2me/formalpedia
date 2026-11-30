-- Prove2me | Theorems.hex_3f.hex_b3.Thm_GroundTheory_Automorphic_GodementJacquet_exists_lintegral_lt_top
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_lintegral_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:02.558894+00:00
-- url     : https://prove2.me/theorems/3fb3a68c-4596-559c-89c6-7f859cb9e297
-- title:
--   Godement Jacquet: exists lintegral lt top
-- statement:
--   The Godement Jacquet construction uses the exists lintegral lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L120-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L120-L298

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]

theorem GroundTheory.Automorphic.GodementJacquet.exists_lintegral_lt_top (hσ : IsSmooth σ) [σ.IsIrreducible] (hc : IsCuspidal σ)
    (θ : levi F n β →* ℝ≥0) (hθ : Continuous θ) (μ : Measure (levi F n β)) [μ.IsHaarMeasure] :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℂ, s₀ < s.re → ∀ (w : W) (ℓ : Module.Dual ℂ W),
      ℓ ∈ smoothVectors (Representation.dual σ) → ∀ k : Set.range β → ℤ,
        ∫⁻ m, {m : levi F n β | ∀ b, k b ≤ blockOrd F b m}.indicator
          (fun m => ‖coeffIntegrand σ θ w ℓ s m‖ₑ) m ∂μ < ⊤ := by sorry
