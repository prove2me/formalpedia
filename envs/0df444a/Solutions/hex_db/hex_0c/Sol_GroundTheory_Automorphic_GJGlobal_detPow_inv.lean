-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.detPow_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:42.567326+00:00
-- url     : https://prove2.me/submissions/82b6a783-160c-4651-9fa4-94001a51657d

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
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) (w : ℂ) : detPow g⁻¹ w = detPow g (-w) := by
  unfold detPow
  rw [map_inv, Complex.cpow_neg]
  have hpos : (0 : ℝ) < (detModule K n g : ℝ) := (detModule K n g).2
  have e : (((detModule K n g)⁻¹ : {r : ℝ // 0 < r}) : ℝ) = ((detModule K n g : ℝ))⁻¹ := rfl
  rw [e, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_pos.ne)]
end GroundTheory.Automorphic.GJGlobal
