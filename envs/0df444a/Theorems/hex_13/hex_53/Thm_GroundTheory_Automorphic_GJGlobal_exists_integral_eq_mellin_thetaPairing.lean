-- Prove2me | Theorems.hex_13.hex_53.Thm_GroundTheory_Automorphic_GJGlobal_exists_integral_eq_mellin_thetaPairing
-- name    : GroundTheory.Automorphic.GJGlobal.exists_integral_eq_mellin_thetaPairing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:33.813013+00:00
-- url     : https://prove2.me/theorems/13531e06-8262-5060-b9c9-f18322d08f03
-- title:
--   GJGlobal: exists integral eq mellin theta Pairing
-- statement:
--   The GJGlobal construction uses the exists integral eq mellin theta Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L305-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L305-L440

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {φ₁ φ₂ Ξ : AdelicGLn.AdelicGL K n → ℂ}

theorem GroundTheory.Automorphic.GJGlobal.exists_integral_eq_mellin_thetaPairing (hn : 0 < n) (ν : Measure (AdelicGLn.AdelicGL K n))
    [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ₁ φ₂ Ξ : AdelicGLn.AdelicGL K n → ℂ) (w : ℂ) (B : ℝ → ℝ),
      Continuous φ₁ → Continuous φ₂ → Continuous Ξ → AutomorphicForm.IsLeftInvariant φ₁ →
      (∀ (s : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
        φ₁ (centralSection K n s * x) = φ₁ x) →
      (∀ (t : {r : ℝ // 0 < r}) (x y : AdelicGLn.AdelicGL K n), x ∈ normOneGL K n →
        y ∈ normOneGL K n →
        Summable (fun γ : GL (Fin n) K =>
          ‖Ξ (centralSection K n t * x⁻¹ * AdelicGLn.diagonal K n γ * y)‖) ∧
        ‖φ₂ x‖ * ‖φ₁ y‖ * ∑' γ : GL (Fin n) K,
          ‖Ξ (centralSection K n t * x⁻¹ * AdelicGLn.diagonal K n γ * y)‖ ≤ B t) →
      IntegrableOn (fun t : ℝ => t ^ (w.re - 1) * B t) (Ioi 0) →
      Integrable (fun g => Ξ g * matrixCoeff μ φ₁ φ₂ g * detPow g w) ν ∧
      ∫ g, Ξ g * matrixCoeff μ φ₁ φ₂ g * detPow g w ∂ν =
        (c : ℂ) * mellin (fun t : ℝ => if h : 0 < t then thetaPairing μ φ₁ φ₂ Ξ ⟨t, h⟩ else 0) w := by sorry
