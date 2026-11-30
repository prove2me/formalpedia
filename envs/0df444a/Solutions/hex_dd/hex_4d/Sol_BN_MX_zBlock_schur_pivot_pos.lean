-- Prove2me | solution 1 for BN.MX_zBlock_schur_pivot_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:43:13.25728+00:00
-- url     : https://prove2.me/submissions/9f75be22-497c-4afa-ad34-1a7ee1632c1c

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
import Theorems.hex_52.hex_01.Thm_BN_MX_zBlock_posDef
import Theorems.hex_16.hex_50.Thm_BN_schurComplementEntry_diag_pos_of_posDef
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (e : Fin m → Fin k) (he : e.Injective) {i : Fin k}
    (hi : i ∉ Set.range e) :
    0 < schurComplementEntry
      ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p))) e i i :=
  schurComplementEntry_diag_pos_of_posDef (MX_zBlock_posDef s t ρ x hs ht hρ) e he hi
end BN
