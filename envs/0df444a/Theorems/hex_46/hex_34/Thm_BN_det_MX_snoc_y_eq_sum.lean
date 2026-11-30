-- Prove2me | Theorems.hex_46.hex_34.Thm_BN_det_MX_snoc_y_eq_sum
-- name    : BN.det_MX_snoc_y_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:04:57.582553+00:00
-- url     : https://prove2.me/theorems/46340142-c9bd-58bc-8cff-ca2e78492dda
-- title:
--   BN: det MX snoc y eq sum
-- statement:
--   EL04: expand a `y`-row numerator in the diagonal summands on `I`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L638-L652
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L638-L652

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

theorem BN.det_MX_snoc_y_eq_sum (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (e : Fin m → Fin k) (he : e.Injective) {jidx : Fin k} {ℓ : Fin p}
    (hj : jidx ∉ Set.range e) :
    ((M (Xconfig s t ρ x)).submatrix
        (elimRowY e ℓ) (idxZ (p := p) ∘ elimSnoc e jidx)).det =
      ∑ S ∈ (elimI m).powerset,
        (∏ i ∈ S, elimIDiag s (configD t ρ x) e i) *
          ((elimGramZY s t (ρ ℓ) (x ℓ) e jidx).submatrix
            (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ)
            (Subtype.val)).det := by sorry
