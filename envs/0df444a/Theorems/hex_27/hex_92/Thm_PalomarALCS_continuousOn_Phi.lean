-- Prove2me | Theorems.hex_27.hex_92.Thm_PalomarALCS_continuousOn_Phi
-- name    : PalomarALCS.continuousOn_Phi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:54.169315+00:00
-- url     : https://prove2.me/theorems/2792a088-b0f1-5e26-a86f-a564e2d8a6d7
-- title:
--   Palomar ALCS: continuous On Phi
-- statement:
--   **Corollary 1.6** (`cor:p-infty-solution-continuous`): for `p = ∞` and every input
--   `u ∈ L^∞(ℝ₊; U)`, `t ↦ Φ t u` is continuous on `[0, ∞)`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/Solution.lean#L55-L74
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/Solution.lean#L55-L74

module
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
public import Definitions.hex_24.hex_ee.Def_ALCS_Solution
public import Theorems.hex_ce.hex_e0.Thm_ALCS_continuousOn_Phi

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
open PalomarALCS
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
local notation "L∞(ℝ₊; " U ")" => Lp U ∞ (volume.restrict (Set.Ici (0 : ℝ)))

theorem PalomarALCS.continuousOn_Phi
    (T : ℝ → X →L[𝕜] X)
    (Φ : ℝ → L∞(ℝ₊; U) →L[𝕜] X)
    -- `T` is a strongly continuous semigroup on `X`:
    (hT_zero : T 0 = ContinuousLinearMap.id 𝕜 X)
    (hT_semigroup : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → T (t + s) = (T t).comp (T s))
    (hT_cont : ∀ x : X, Tendsto (fun t => T t x) (𝓝[≥] 0) (𝓝 x))
    -- concatenation identity `Φ_{τ+t} (u ◇_τ v) = T_t (Φ_τ u) + Φ_t v`,
    -- where `w` represents the concatenation `u ◇_τ v`:
    (hΦ_concat : ∀ τ t : ℝ, 0 ≤ τ → 0 ≤ t →
      ∀ u v w : L∞(ℝ₊; U),
      (⇑w =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
        (fun s => if s < τ then u s else v (s - τ))) →
      Φ (τ + t) w = T t (Φ τ u) + Φ t v)
    (u : L∞(ℝ₊; U)) :
    ContinuousOn (fun t => Φ t u) (Set.Ici 0) := by sorry
