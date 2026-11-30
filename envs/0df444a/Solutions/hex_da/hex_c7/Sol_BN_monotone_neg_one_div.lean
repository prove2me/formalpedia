-- Prove2me | solution 1 for BN.monotone_neg_one_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:00:35.145826+00:00
-- url     : https://prove2.me/submissions/1cab4969-8a91-4e07-a28c-4d482875b21c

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
import Theorems.hex_72.hex_a5.Thm_BN_neg_one_div_le_neg_one_div

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {k : ℕ} {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) (hmono : Monotone t) :
    Monotone (fun i ↦ -1 / t i) :=
  fun _ _ hij ↦ neg_one_div_le_neg_one_div (ht _) (ht _) (hmono hij)
end BN
