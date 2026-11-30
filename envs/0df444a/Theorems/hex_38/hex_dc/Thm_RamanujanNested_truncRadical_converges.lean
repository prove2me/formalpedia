-- Prove2me | Theorems.hex_38.hex_dc.Thm_RamanujanNested_truncRadical_converges
-- name    : RamanujanNested.truncRadical_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:43.395031+00:00
-- url     : https://prove2.me/theorems/38dc1392-d633-5e6e-a3f8-a45aefb82aca
-- title:
--   Ramanujan Nested: trunc Radical converges
-- statement:
--   **Section 4.1, convergence.** For coefficients bounded above by `A` and
--   nonnegative, the truncated radical `truncRadical a N` converges to a finite
--   real limit as `N → ∞`. This is the paper's actual stated conclusion for
--   Section 4.1's main sufficient condition.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Convergence.lean#L25-L33
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Convergence.lean#L25-L33

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.truncRadical_converges {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ)
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ A) :
    ∃ L : ℝ, Tendsto (truncRadical a) atTop (𝓝 L) := by sorry
