-- Prove2me | Theorems.hex_23.hex_7f.Thm_BN_MX_z_z_diag
-- name    : BN.MX_z_z_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:27.902015+00:00
-- url     : https://prove2.me/theorems/237f21db-165c-5a96-9934-62b7a681fa17
-- title:
--   BN: MX z z diag
-- statement:
--   Diagonal `z`-block: `M_{ii} = sᵢ² (1 + tᵢ²)² + sᵢ dᵢ`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L429-L506
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L429-L506

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.MX_z_z_diag (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (i : Fin k) :
    M (Xconfig s t ρ x) (idxZ i) (idxZ i) =
      s i * s i * (1 + t i * t i) ^ 2 + s i * configD t ρ x i := by sorry
