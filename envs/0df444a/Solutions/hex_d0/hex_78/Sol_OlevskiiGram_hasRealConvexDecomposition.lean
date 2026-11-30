-- Prove2me | solution 1 for OlevskiiGram.hasRealConvexDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:19:48.190855+00:00
-- url     : https://prove2.me/submissions/d2a81f2b-997f-4792-af69-7a069039bf1a

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_a4.hex_90.Thm_OlevskiiGram_matrixToEuclidean_mem_convexHull_rankOneCube_of_loewner
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    (d : Type*) [Fintype d] [DecidableEq d] :
    HasRealConvexDecomposition d := by
  classical
  intro T hT hTbetween
  have hconv :=
    matrixToEuclidean_mem_convexHull_rankOneCube_of_loewner T hT hTbetween
  rw [mem_convexHull_iff_exists_fintype] at hconv
  rcases hconv with ⟨ι, hι, w, z, hw, hsum, hz, hcenter⟩
  letI : Fintype ι := hι
  let m := Fintype.card ι
  have hm : 0 < m := by
    by_contra hnot
    have hzero : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos hnot
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
    simp at hsum
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let p : Fin m → ℝ := fun r => w (e.symm r)
  have hz_rank :
      ∀ r : Fin m, ∃ q : d → ℝ,
        InRealUnitCube q ∧ z (e.symm r) = matrixToEuclidean (realRankOne q) := by
    intro r
    rcases hz (e.symm r) with ⟨R, ⟨q, hq, hR⟩, hzR⟩
    exact ⟨q, hq, by rw [← hzR, hR]⟩
  let q : Fin m → d → ℝ := fun r => Classical.choose (hz_rank r)
  have hqcube : ∀ r, InRealUnitCube (q r) :=
    fun r => (Classical.choose_spec (hz_rank r)).1
  have hz_eq : ∀ r, z (e.symm r) = matrixToEuclidean (realRankOne (q r)) :=
    fun r => (Classical.choose_spec (hz_rank r)).2
  have hp : ∀ r, 0 ≤ p r := fun r => hw (e.symm r)
  have hpsum : ∑ r, p r = 1 := by
    rw [← hsum]
    symm
    simpa [p] using Equiv.sum_comp e
      (fun r : Fin m => w (e.symm r))
  have hcenter_fin :
      ∑ r : Fin m, p r • z (e.symm r) = matrixToEuclidean T := by
    rw [← hcenter]
    symm
    simpa [p] using Equiv.sum_comp e
      (fun r : Fin m => w (e.symm r) • z (e.symm r))
  have hvec :
      ∑ r : Fin m, p r • matrixToEuclidean (realRankOne (q r)) =
        matrixToEuclidean T := by
    simpa [hz_eq] using hcenter_fin
  refine ⟨m, hm, p, q, hp, hpsum, hqcube, ?_⟩
  intro a b
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (d × d) => v (a, b)) hvec
  simpa [matrixToEuclidean, realRankOne, smul_eq_mul, mul_assoc, mul_left_comm,
    mul_comm] using hcoord.symm
end OlevskiiGram
