-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.integral_norm_sq_frozenOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:15:14.143098+00:00
-- url     : https://prove2.me/submissions/e984ce19-f1d8-4407-aa29-1014fa0d1bea

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_0a.hex_21.Thm_GroundTheory_Automorphic_Sobolev_exists_schwartz_frozenOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {v : EuclideanSpace ℝ (Fin n) → ℂ} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ‖frozenOp A a m x₀ v x‖ ^ 2 =
      ∫ ξ, (2 * π) ^ (2 * m) * ‖prinSymbol A a m x₀ ξ‖ ^ 2 * ‖𝓕 v ξ‖ ^ 2 := by
  obtain ⟨ψ, hψ, hFψ⟩ := exists_schwartz_frozenOp (A := A) (a := a) (m := m) hv hvc x₀
  have e : (fun x ↦ ‖frozenOp A a m x₀ v x‖ ^ 2) = fun x ↦ ‖ψ x‖ ^ 2 := funext fun x ↦ by rw [hψ]
  rw [e, ← integral_norm_sq_fourier]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ hFψ ξ)
end GroundTheory.Automorphic.Sobolev
