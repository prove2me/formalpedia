-- Prove2me | solution 1 for BN.IsCompletelyPositive.posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:10.274985+00:00
-- url     : https://prove2.me/submissions/dbdd8a14-64a9-4fc6-9f27-06ec8e205fd6

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Theorems.hex_d6.hex_18.Thm_BN_posSemidef_vecMulVec_self

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ} (hC : IsCompletelyPositive C) :
    C.PosSemidef := by
  obtain ⟨_, p, _, rfl⟩ := hC
  exact posSemidef_sum _ fun a _ ↦ posSemidef_vecMulVec_self (p a)
end IsCompletelyPositive
end BN
