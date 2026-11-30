-- Prove2me | solution 1 for BN.elimColArg_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:10:20.256444+00:00
-- url     : https://prove2.me/submissions/0bb7022a-dba8-4f48-9944-7c0e3f25c255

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
import Theorems.hex_bb.hex_3d.Thm_BN_elimSnoc_monotone

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (t : Fin k → ℝ) (hmono : Monotone t)
    {m : ℕ} {e : Fin m → Fin k} (he : Monotone e)
    {jidx : Fin k} (hj : ∀ i, e i ≤ jidx) :
    Monotone (elimColArg t e jidx) :=
  hmono.comp (elimSnoc_monotone he hj)
end BN
