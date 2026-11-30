-- Prove2me | solution 1 for BN.truncatedSquare_minor_nonneg_of_small_or_chamber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:49:25.397859+00:00
-- url     : https://prove2.me/submissions/a7bb6530-bd42-4b07-9b5d-09386cbc7233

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
import Theorems.hex_e3.hex_f4.Thm_BN_truncatedSquare_submatrix_eq
import Theorems.hex_0f.hex_b6.Thm_BN_truncatedSquare_det_nonneg_of_small_or_chamber

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {r c k : ℕ}
    {a : Fin r → ℝ} {t : Fin c → ℝ} (ha : Monotone a) (ht : Monotone t)
    (I : Fin k → Fin r) (J : Fin k → Fin c)
    (hI : Monotone I) (hJ : Monotone J)
    (h : k ≤ 3 ∨ (∃ _ : NeZero k, t (J 0) ≤ a (I 0)) ∨
      (∃ _ : NeZero k, a (I (finLast k)) ≤ t (J 0))) :
    0 ≤ ((truncatedSquare a t).submatrix I J).det := by
  rw [truncatedSquare_submatrix_eq]
  refine truncatedSquare_det_nonneg_of_small_or_chamber (ha.comp hI) (ht.comp hJ) ?_
  rcases h with hn | ⟨_, hcol⟩ | ⟨_, hch⟩
  · exact Or.inl hn
  · exact Or.inr (Or.inl ⟨inferInstance, hcol⟩)
  · exact Or.inr (Or.inr ⟨inferInstance, hch⟩)
end BN
