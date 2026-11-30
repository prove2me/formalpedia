-- Prove2me | Theorems.hex_27.hex_bd.Thm_GlobalTheory_ThK_Dbl_Dense_exists_vacuum
-- name    : GlobalTheory.ThK.Dbl.Dense.exists_vacuum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:26:23.963844+00:00
-- url     : https://prove2.me/theorems/27bda5c8-365a-526a-8701-6dc4f43385a5
-- title:
--   Dense: exists vacuum
-- statement:
--   The Dense construction uses the exists vacuum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/DenseG.lean#L52-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/DenseG.lean#L52-L106

import Mathlib
import Definitions.hex_72.hex_df.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchwartzFunctionalEqZeroOfDense
import Definitions.hex_89.hex_90.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.ThK.Dbl.Dense.exists_vacuum (T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hT : ∀ x y, T x y = T y x) (J : V × V →ₗ[ℝ] V × V)
    (h1 : ∀ p q, om T (J p) q = -om T p (J q)) (h2 : ∀ p q, om T (J p) (J q) = om T p q)
    (h3 : ∀ p, p ≠ 0 → 0 < om T p (J p)) :
    ∃ (Q Q' : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : SchwartzMap V ℂ), (∀ x, x ≠ 0 → 0 < Q x x) ∧
      (∀ x, f x = 1 * Complex.exp (-(Q x x : ℂ) - Complex.I * (Q' x x : ℂ))) ∧
      ∀ p x, fderiv ℝ f x (J p).1 + (-(2 * Real.pi * Complex.I) * (T x (J p).2 : ℂ)) * f x =
        Complex.I * (fderiv ℝ f x p.1 + (-(2 * Real.pi * Complex.I) * (T x p.2 : ℂ)) * f x) := by sorry
