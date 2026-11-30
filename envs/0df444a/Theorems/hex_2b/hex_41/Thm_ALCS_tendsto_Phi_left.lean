-- Prove2me | Theorems.hex_2b.hex_41.Thm_ALCS_tendsto_Phi_left
-- name    : ALCS.tendsto_Phi_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:58.789778+00:00
-- url     : https://prove2.me/theorems/2b417daf-32ba-5d71-a336-36bd5cb509b7
-- title:
--   ALCS: tendsto Phi left
-- statement:
--   Step 3 (left continuity): for `p < ∞` and `τ > 0`, `Φ (τ - h) u → Φ τ u` as `h → 0⁺`.
--   With `u_h := u (h + ·)`, one has `u = u ⋄_h u_h`, hence
--   `Φ τ u - Φ (τ - h) u = T (τ - h) (Φ h u) + Φ (τ - h) (u_h - u)`, so that
--   `‖Φ τ u - Φ (τ - h) u‖ ≤ K ‖Φ h u‖ + ‖Φ τ‖ ‖u_h - u‖`, where `K` bounds `‖T s‖` on `[0, τ]`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L74-L118
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L74-L118

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_64.hex_b7.Def_ALCS_ContinuityFiniteP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)

theorem ALCS.tendsto_Phi_left [CompleteSpace X] (hp : p ≠ ∞) (u : Lp U p muPlus)
    (τ : ℝ) (hτ : 0 < τ) :
    Tendsto (fun h => S.Φ (τ - h) u) (𝓝[≥] 0) (𝓝 (S.Φ τ u)) := by sorry
