-- Prove2me | solution 1 for BN.isCompletelyPositive_M_gram_iff_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:45:17.7328+00:00
-- url     : https://prove2.me/submissions/25ba4702-fe61-4a90-8c56-34980c682d83

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_72.hex_17.Thm_BN_gram_isSymm
import Theorems.hex_25.hex_ab.Thm_BN_gram_eq_zero_of_left
import Theorems.hex_78.hex_e5.Thm_BN_gram_submatrix
import Theorems.hex_a9.hex_d2.Thm_BN_isCompletelyPositive_M_iff_submatrix

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (z : n → Fin 2 → ℝ) :
    IsCompletelyPositive (M (gram z)) ↔
      IsCompletelyPositive (M (gram fun i : {i // z i ≠ 0} => z i)) := by
  have he : Function.Injective (fun i : {i // z i ≠ 0} => (i : n)) :=
    Subtype.val_injective
  have hzero : ∀ i, i ∉ Set.range (fun i : {i // z i ≠ 0} => (i : n)) →
      ∀ j, gram z i j = 0 := by
    intro i hi j
    have hz : z i = 0 := by
      contrapose! hi
      exact ⟨⟨i, hi⟩, rfl⟩
    exact gram_eq_zero_of_left hz j
  rw [isCompletelyPositive_M_iff_submatrix (gram_isSymm z) he hzero, gram_submatrix]
  rfl
end BN
