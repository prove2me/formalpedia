-- Prove2me | solution 1 for PalomarALCS.zero_class
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:12.557986+00:00
-- url     : https://prove2.me/submissions/8916ca66-c275-41e7-b1b8-a3be571f48ae

module
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
public import Definitions.hex_24.hex_ee.Def_ALCS_Solution
public import Theorems.hex_70.hex_00.Thm_ALCS_zero_class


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
namespace PalomarALCS
theorem _root_.solution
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
      Φ (τ + t) w = T t (Φ τ u) + Φ t v) :
    Tendsto (fun t => ‖Φ t‖) (𝓝[≥] 0) (𝓝 0) := by
  let S : ALCS 𝕜 X U ∞ :=
    { T := T, T_zero := hT_zero, T_add := hT_semigroup, T_cont := hT_cont,
      Φ := Φ, composition := hΦ_concat }
  exact S.zero_class
end PalomarALCS
