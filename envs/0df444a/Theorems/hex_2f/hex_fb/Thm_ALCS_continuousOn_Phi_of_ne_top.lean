-- Prove2me | Theorems.hex_2f.hex_fb.Thm_ALCS_continuousOn_Phi_of_ne_top
-- name    : ALCS.continuousOn_Phi_of_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:50.523657+00:00
-- url     : https://prove2.me/theorems/2ffb9004-6fb3-4d59-821d-56361d755d06
-- title:
--   ALCS: continuous On Phi of ne top
-- statement:
--   **Proposition 1.3** (`prop:finite-p-solution-continuous`).
--   For `p ∈ [1, ∞)` and every input `u ∈ L^p(ℝ₊; U)`, the map `t ↦ Φ t u` is continuous
--   on `ℝ₊ = [0, ∞)`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L123-L159
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L123-L159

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

theorem ALCS.continuousOn_Phi_of_ne_top [CompleteSpace X] (hp : p ≠ ∞) (u : Lp U p muPlus) :
    ContinuousOn (fun t => S.Φ t u) (Set.Ici 0) := by sorry
