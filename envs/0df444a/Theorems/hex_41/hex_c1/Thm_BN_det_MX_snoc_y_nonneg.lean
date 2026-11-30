-- Prove2me | Theorems.hex_41.hex_c1.Thm_BN_det_MX_snoc_y_nonneg
-- name    : BN.det_MX_snoc_y_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:19:08.933432+00:00
-- url     : https://prove2.me/theorems/41c1655d-fb9c-5813-bd99-5b1acad236e9
-- title:
--   BN: det MX snoc y nonneg
-- statement:
--   EL11: a `y`-row numerator minor is nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1112-L1133
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1112-L1133

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.det_MX_snoc_y_nonneg (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    {m : ℕ} {e : Fin m → Fin k} (he : StrictMono e) {jidx : Fin k} {ℓ : Fin p}
    (hj : jidx ∉ Set.range e) (hjlt : ∀ i, e i ≤ jidx) :
    0 ≤ ((M (Xconfig s t ρ x)).submatrix
        (elimRowY e ℓ) (idxZ (p := p) ∘ elimSnoc e jidx)).det := by sorry
