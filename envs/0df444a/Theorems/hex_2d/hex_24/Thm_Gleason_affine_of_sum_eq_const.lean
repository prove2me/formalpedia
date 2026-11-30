-- Prove2me | Theorems.hex_2d.hex_24.Thm_Gleason_affine_of_sum_eq_const
-- name    : Gleason.affine_of_sum_eq_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:40:10.991961+00:00
-- url     : https://prove2.me/theorems/2d240c88-6fc4-5edd-9111-9be5cbf5a90e
-- title:
--   Gleason: affine of sum eq const
-- statement:
--   **Warmup Theorem I (CKM §3).** A bounded `f : [0, 1] → ℝ` such that `f a + f b + f c` has
--   the same value `w` whenever `a + b + c = 1` is affine: `f a = (w − 3 f 0) a + f 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Warmup.lean#L123-L153
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Warmup.lean#L123-L153

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
set_option autoImplicit false
@[expose] public section
public section
open Gleason

theorem Gleason.affine_of_sum_eq_const {f : ℝ → ℝ} {w K : ℝ}
    (hK : ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → |f a| ≤ K)
    (h : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 →
      a + b + c = 1 → f a + f b + f c = w) :
    ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → f a = (w - 3 * f 0) * a + f 0 := by sorry
