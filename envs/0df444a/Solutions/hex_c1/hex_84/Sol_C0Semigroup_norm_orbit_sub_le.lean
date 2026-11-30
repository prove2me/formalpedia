-- Prove2me | solution 1 for C0Semigroup.norm_orbit_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:05.120591+00:00
-- url     : https://prove2.me/submissions/6e799c64-27b8-4534-afe0-7ad1f0784072

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Theorems.hex_5a.hex_73.Thm_C0Semigroup_orbit_sub

set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)
namespace C0Semigroup
theorem _root_.solution (y : X) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    ‖S.T (a + h) y - S.T a y‖ ≤ ‖S.T a‖ * ‖S.T h y - y‖ := by
  rw [S.orbit_sub y a h ha hh]
  apply ContinuousLinearMap.le_opNorm
end C0Semigroup
