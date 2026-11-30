-- Prove2me | solution 1 for BN.truncatedSquare_isTotallyNonnegative_of_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:12.022971+00:00
-- url     : https://prove2.me/submissions/533cea8f-4ef0-4dc1-a84b-dc47c7e53aff

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_dd.hex_aa.Thm_BN_truncatedSquare_minor_nonneg_of_small_or_chamber

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {r c : ℕ}
    {a : Fin r → ℝ} {t : Fin c → ℝ} (ha : Monotone a) (ht : Monotone t) :
    ∀ _k ≤ 3, ∀ I : Fin _k → Fin r, ∀ J : Fin _k → Fin c,
      StrictMono I → StrictMono J →
        0 ≤ ((truncatedSquare a t).submatrix I J).det :=
  fun _k hk I J hI hJ =>
    truncatedSquare_minor_nonneg_of_small_or_chamber ha ht I J
      hI.monotone hJ.monotone (Or.inl hk)
end BN
