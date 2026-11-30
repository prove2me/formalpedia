-- Prove2me | solution 1 for AtlasLightBending.finite_angle_bridge
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-11-29T17:14:52.512134+00:00
-- url     : https://prove2.me/submissions/c7291e04-7dc3-44e1-8f79-2b41773ae718

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Targets

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Finite signed angle: the denominator is `1` at `ε = 0` and nonzero nearby, and the genuine `ε`-derivatives at `0`
of `θ_ε(s)` and of `Θ_ε(L)` are `ξ¹'(s)` and `D_ξ(L)`. -/
def FiniteAngleBridge : Prop :=
  ∀ b : ℝ, ∀ ξ : ℝ → Pt 4, Differentiable ℝ ξ → ∀ s L : ℝ,
    vel (qFam b ξ 0) s 3 = 1 ∧
    (∀ᶠ ε in 𝓝 (0 : ℝ), vel (qFam b ξ ε) s 3 ≠ 0) ∧
    rayAngle b ξ 0 s = 0 ∧
    HasDerivAt (fun ε => rayAngle b ξ ε s) (vel ξ s 1) 0 ∧
    HasDerivAt (fun ε => angleDiff b ξ ε L) (deflD ξ L) 0

end AtlasLightBending.Targets
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem hasDerivAt_q0 (b s : ℝ) (μ : Fin 4) : HasDerivAt (fun t => q0 b t μ) (kVec μ) s := by
  fin_cases μ
  · simpa [q0, kVec] using hasDerivAt_id' s
  · simpa [q0, kVec] using hasDerivAt_const s b
  · simpa [q0, kVec] using hasDerivAt_const s (0 : ℝ)
  · simpa [q0, kVec] using hasDerivAt_id' s

theorem differentiable_comp {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ) (μ : Fin 4) :
    Differentiable ℝ fun t => ξ t μ := fun t => differentiableAt_pi.1 (hξ t) μ

theorem hasDerivAt_comp {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ) (s : ℝ) (μ : Fin 4) :
    HasDerivAt (fun t => ξ t μ) (vel ξ s μ) s := (differentiable_comp hξ μ s).hasDerivAt

theorem vel_qFam {b : ℝ} {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ) (ε s : ℝ) (μ : Fin 4) :
    vel (qFam b ξ ε) s μ = kVec μ + ε * vel ξ s μ := by
  have h := (hasDerivAt_q0 b s μ).add ((hasDerivAt_comp hξ s μ).const_mul ε)
  exact h.deriv

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

variable {b : ℝ} {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ)
include hξ

theorem rayAngle_eq (ε s : ℝ) :
    rayAngle b ξ ε s = Real.arctan ((ε * vel ξ s 1) / (1 + ε * vel ξ s 3)) := by
  simp [rayAngle, vel_qFam hξ, kVec]

theorem vel3_zero (s : ℝ) : vel (qFam b ξ 0) s 3 = 1 := by
  simp [vel_qFam hξ, kVec]

theorem vel3_eventually (s : ℝ) : ∀ᶠ ε in 𝓝 (0 : ℝ), vel (qFam b ξ ε) s 3 ≠ 0 := by
  have hc : Continuous fun ε : ℝ => 1 + ε * vel ξ s 3 := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℝ) + 0 * vel ξ s 3 ≠ 0)] with ε hε
  simpa [vel_qFam hξ, kVec] using hε

theorem rayAngle_zero (s : ℝ) : rayAngle b ξ 0 s = 0 := by
  rw [rayAngle_eq hξ]; simp

theorem hasDerivAt_rayAngle (s : ℝ) :
    HasDerivAt (fun ε => rayAngle b ξ ε s) (vel ξ s 1) 0 := by
  have e : (fun ε => rayAngle b ξ ε s) = fun ε => Real.arctan ((ε * vel ξ s 1) / (1 + ε * vel ξ s 3)) := by
    funext ε; exact rayAngle_eq hξ ε s
  rw [e]
  have hnum : HasDerivAt (fun ε : ℝ => ε * vel ξ s 1) (1 * vel ξ s 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).mul_const _
  have hden : HasDerivAt (fun ε : ℝ => 1 + ε * vel ξ s 3) (1 * vel ξ s 3) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add 1
  have hq := hnum.fun_div hden (by simp)
  have h := hq.arctan
  refine h.congr_deriv ?_
  simp

theorem hasDerivAt_angleDiff (L : ℝ) :
    HasDerivAt (fun ε => angleDiff b ξ ε L) (deflD ξ L) 0 :=
  (hasDerivAt_rayAngle hξ (-L)).sub (hasDerivAt_rayAngle hξ L)

end AtlasLightBending.Proofs
end

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending
open AtlasLightBending.Proofs

theorem solution :
  ∀ b : ℝ, ∀ ξ : ℝ → Pt 4, Differentiable ℝ ξ → ∀ s L : ℝ,
    vel (qFam b ξ 0) s 3 = 1 ∧
    (∀ᶠ ε in 𝓝 (0 : ℝ), vel (qFam b ξ ε) s 3 ≠ 0) ∧
    rayAngle b ξ 0 s = 0 ∧
    HasDerivAt (fun ε => rayAngle b ξ ε s) (vel ξ s 1) 0 ∧
    HasDerivAt (fun ε => angleDiff b ξ ε L) (deflD ξ L) 0 := by
  intro b ξ hξ s L
  exact ⟨vel3_zero hξ s, vel3_eventually hξ s, rayAngle_zero hξ s, hasDerivAt_rayAngle hξ s,
    hasDerivAt_angleDiff hξ L⟩
