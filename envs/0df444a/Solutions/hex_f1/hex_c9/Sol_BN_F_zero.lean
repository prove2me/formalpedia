-- Prove2me | solution 1 for BN.F_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:43:56.295133+00:00
-- url     : https://prove2.me/submissions/50382f95-80c1-43b3-9a08-7248472762a6

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution : F (A := (0 : Matrix n n ℝ)) isHermitian_zero = 0 := by
  have hz : (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian).eigenvalues₀ = 0 := by
    have h := (IsHermitian.eigenvalues_eq_zero_iff
        (A := (0 : Matrix n n ℝ)) isHermitian_zero).2 rfl
    funext i
    simpa [IsHermitian.eigenvalues] using
      congr_fun h ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) i)
  dsimp [F]
  split_ifs <;> simp [hz]
end BN
