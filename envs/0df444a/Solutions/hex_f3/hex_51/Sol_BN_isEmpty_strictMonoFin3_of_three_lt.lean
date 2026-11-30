-- Prove2me | solution 1 for BN.isEmpty_strictMonoFin3_of_three_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:52.266451+00:00
-- url     : https://prove2.me/submissions/29cacef5-d019-443f-b7f9-b228f9587e7b

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {r : ℕ} (hr : 3 < r) :
    IsEmpty (StrictMonoFin3 r) :=
  ⟨fun ⟨f, hf⟩ ↦
    Fintype.not_injective_of_card_lt f (by simpa [Fintype.card_fin] using hr) hf.injective⟩
end BN
