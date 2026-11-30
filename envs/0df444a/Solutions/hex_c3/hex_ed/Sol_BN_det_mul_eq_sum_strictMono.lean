-- Prove2me | solution 1 for BN.det_mul_eq_sum_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:29.598528+00:00
-- url     : https://prove2.me/submissions/1547cbc1-08e0-47b4-992f-1beb7cc73706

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
import Theorems.hex_20.hex_a8.Thm_BN_det_mul_eq_sum_comp
import Theorems.hex_4c.hex_fa.Thm_BN_det_submatrix_eq_zero_of_not_injective


set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin k) ℝ) :
    (P * Q).det =
      ∑ S : StrictMonoFin k m,
        (P.submatrix id S.1).det * (Q.submatrix S.1 id).det := by
  classical
  rw [det_mul_eq_sum_comp]
  have hzero :
      ∑ p : Fin k → Fin m, (P.submatrix id p).det * ∏ i, Q (p i) i =
        ∑ p : {u : Fin k → Fin m // Function.Injective u},
          (P.submatrix id p.1).det * ∏ i, Q (p.1 i) i := by
    have hfilter :
        ∑ p ∈ univ.filter Function.Injective,
            (P.submatrix id p).det * ∏ i, Q (p i) i =
          ∑ p : Fin k → Fin m, (P.submatrix id p).det * ∏ i, Q (p i) i := by
      refine sum_subset (filter_subset _ _) ?_
      intro p _ hp
      have : ¬ Function.Injective p := by simpa using hp
      simp [det_submatrix_eq_zero_of_not_injective P (Or.inr this)]
    rw [← hfilter]
    exact sum_subtype (univ.filter Function.Injective)
      (fun p => by simp [mem_filter])
      (fun p => (P.submatrix id p).det * ∏ i, Q (p i) i)
  rw [hzero, ← Equiv.sum_comp (equivInjOfStrictMono k m)]
  simp only [equivInjOfStrictMono, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  have hπ : ∀ π : Equiv.Perm (Fin k),
      (P.submatrix id (S.1 ∘ π)).det * ∏ i, Q (S.1 (π i)) i =
        Equiv.Perm.sign π * (P.submatrix id S.1).det * ∏ i, Q (S.1 (π i)) i := by
    intro π
    have hsub : P.submatrix id (S.1 ∘ π) = (P.submatrix id S.1).submatrix id π := by
      ext; simp
    rw [hsub, det_permute']
  refine Eq.trans (sum_congr rfl fun π _ => hπ π) ?_
  have hfactor :
      ∑ π : Equiv.Perm (Fin k),
          Equiv.Perm.sign π * (P.submatrix id S.1).det * ∏ i, Q (S.1 (π i)) i =
        (P.submatrix id S.1).det *
          ∑ π : Equiv.Perm (Fin k), Equiv.Perm.sign π * ∏ i, Q (S.1 (π i)) i := by
    have hπmul : ∀ π : Equiv.Perm (Fin k),
        Equiv.Perm.sign π * (P.submatrix id S.1).det * ∏ i, Q (S.1 (π i)) i =
          (P.submatrix id S.1).det *
            (Equiv.Perm.sign π * ∏ i, Q (S.1 (π i)) i) := fun π => by ring
    exact (sum_congr rfl fun π _ => hπmul π).trans
      (mul_sum (univ : Finset (Equiv.Perm (Fin k)))
        (fun π => Equiv.Perm.sign π * ∏ i, Q (S.1 (π i)) i)
        (P.submatrix id S.1).det).symm
  exact hfactor.trans <| by
    congr 1
    simp [det_apply', submatrix_apply]
end BN
