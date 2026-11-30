-- Prove2me | solution 1 for BN.truncatedSquare_det_three_mixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:16:01.820497+00:00
-- url     : https://prove2.me/submissions/55577312-4a38-4352-88c5-3af75162c2e6

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_ee.hex_91.Thm_BN_truncatedSquare_eq_zero_of_le
import Theorems.hex_f4.hex_58.Thm_BN_truncatedSquare_eq_unrestricted_of_le

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {a t : Fin 3 → ℝ}
    (h01a : a 0 ≤ a 1) (h1t : a 1 ≤ t 0) (ht0a2 : t 0 ≤ a 2)
    (ha2t1 : a 2 ≤ t 1) (ht01 : t 0 ≤ t 1) (ht12 : t 1 ≤ t 2) :
    0 ≤ (truncatedSquare a t).det := by
  let x := a 1 - a 0
  let u := t 0 - a 1
  let v := a 2 - t 0
  let r := t 1 - a 2
  let q := t 2 - t 1
  have hx : 0 ≤ x := sub_nonneg.mpr h01a
  have hu : 0 ≤ u := sub_nonneg.mpr h1t
  have hv : 0 ≤ v := sub_nonneg.mpr ht0a2
  have hr : 0 ≤ r := sub_nonneg.mpr ha2t1
  have hq : 0 ≤ q := sub_nonneg.mpr ht12
  have h00 : truncatedSquare a t 0 0 = (x + u) ^ 2 := by
    change (max (t 0 - a 0) 0) ^ 2 = (x + u) ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le (h01a.trans h1t)]
    simp [x, u]
  have h01 : truncatedSquare a t 0 1 = (x + u + v + r) ^ 2 := by
    have : a 0 ≤ t 1 := h01a.trans (h1t.trans ht01)
    change (max (t 1 - a 0) 0) ^ 2 = (x + u + v + r) ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le this]
    simp [x, u, v, r]
  have h02 : truncatedSquare a t 0 2 = (x + u + v + r + q) ^ 2 := by
    have : a 0 ≤ t 2 := h01a.trans (h1t.trans (ht01.trans ht12))
    change (max (t 2 - a 0) 0) ^ 2 = (x + u + v + r + q) ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le this]
    simp [x, u, v, r, q]
  have h10 : truncatedSquare a t 1 0 = u ^ 2 := by
    change (max (t 0 - a 1) 0) ^ 2 = u ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le h1t]
  have h11 : truncatedSquare a t 1 1 = (u + v + r) ^ 2 := by
    have : a 1 ≤ t 1 := h1t.trans ht01
    change (max (t 1 - a 1) 0) ^ 2 = (u + v + r) ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le this]
    simp [u, v, r]
  have h12 : truncatedSquare a t 1 2 = (u + v + r + q) ^ 2 := by
    have : a 1 ≤ t 2 := h1t.trans (ht01.trans ht12)
    change (max (t 2 - a 1) 0) ^ 2 = (u + v + r + q) ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le this]
    simp [u, v, r, q]
  have h20 : truncatedSquare a t 2 0 = 0 :=
    truncatedSquare_eq_zero_of_le ht0a2
  have h21 : truncatedSquare a t 2 1 = r ^ 2 := by
    change (max (t 1 - a 2) 0) ^ 2 = r ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le ha2t1]
  have h22 : truncatedSquare a t 2 2 = (r + q) ^ 2 := by
    have : a 2 ≤ t 2 := ha2t1.trans ht12
    change (max (t 2 - a 2) 0) ^ 2 = (r + q) ^ 2
    rw [truncatedSquare_eq_unrestricted_of_le this]
    simp [r, q]
  have hpoly :
      (truncatedSquare a t).det =
        4 * x * u * v * r * q ^ 2 + 4 * x * u * v * r ^ 2 * q +
          2 * x * u * v ^ 2 * q ^ 2 + 4 * x * u * v ^ 2 * r * q +
          2 * x * u ^ 2 * r * q ^ 2 + 2 * x * u ^ 2 * r ^ 2 * q +
          2 * x * u ^ 2 * v * q ^ 2 + 4 * x * u ^ 2 * v * r * q +
          2 * x ^ 2 * v * r * q ^ 2 + 2 * x ^ 2 * v * r ^ 2 * q +
          x ^ 2 * v ^ 2 * q ^ 2 + 2 * x ^ 2 * v ^ 2 * r * q +
          2 * x ^ 2 * u * r * q ^ 2 + 2 * x ^ 2 * u * r ^ 2 * q +
          2 * x ^ 2 * u * v * q ^ 2 + 4 * x ^ 2 * u * v * r * q := by
    rw [det_fin_three]
    simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  rw [hpoly]
  positivity
end BN
