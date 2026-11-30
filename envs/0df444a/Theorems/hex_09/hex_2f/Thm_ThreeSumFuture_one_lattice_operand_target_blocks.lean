-- Prove2me | Theorems.hex_09.hex_2f.Thm_ThreeSumFuture_one_lattice_operand_target_blocks
-- name    : ThreeSumFuture.one_lattice_operand_target_blocks
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T10:19:56.745115+00:00
-- url     : https://prove2.me/theorems/092f0de4-abd3-5427-bdff-15faf5a44e91
-- title:
--   Exact block routing and aggregate work for 3SUM when one operand lies in a short arithmetic progression
-- statement:
--   Suppose the first list consists of arbitrary values $a+dx_i$ in an arithmetic progression, with $d,W$ positive integers and $0\le x_i<W$. The second list $Y$ and the target list $Z$ may contain arbitrary signed integers, repetitions and empty lists. Write each integer uniquely as $v=r+d(Wh+\ell)$ with $0\le r<d$ and $0\le\ell<W$, and let its block be $(r,h)$. Use the unshifted values of $Y$ and subtract $a$ from each target.
--
--   The equality $a+dx_i+y_j=z_k$ holds precisely when the residues agree and either the two blocks coincide with $\ell_z=\ell_y+x_i$, or the target is in the next block with $\ell_z=\ell_y+x_i-W$.
--
--   For each occupied $Y$ block $b$, let $A_b$ be its multiplicity, $B_b$ the number of targets in $b$, and $D_b$ the number in its successor. For every real $s\ge 0$,
--   $$\sum_b\bigl[\min(A_bB_b,s^2)+\min(A_bD_b,s^2)\bigr]\le s(|Y|+|Z|).$$
--   This bounds the aggregate cost of choosing pair enumeration or a dense convolution separately at each matched pair of blocks. The stride, the origin, and the magnitudes of $Y$ and $Z$ do not enter this bound.
-- source:
--   An analysis of a structured case of the Prove2Me colored target producer https://prove2.me/theorems/37eba3bc-5d40-51d7-ab0b-b67f7c509af4. The exact dense convolution routine in the benchmark is https://prove2.me/theorems/5169b87a-d472-544b-9577-2331a8e042c9. Clustered 3SUM and low-doubling methods have a wider literature, including Chan and Lewenstein, https://arxiv.org/abs/1502.05204.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem ThreeSumFuture.one_lattice_operand_target_blocks {nx ny nz : ℕ} (a d W : ℤ) (hd : 0<d) (hw : 0<W)
    (x : Fin nx → ℤ) (y : Fin ny → ℤ) (z : Fin nz → ℤ)
    (hx : ∀ i, 0≤x i ∧ x i<W) :
    let key := fun v : ℤ => (v%d, (v/d)/W)
    let lo := fun v : ℤ => (v/d)%W
    let down := fun b : ℤ × ℤ => (b.1,b.2-1)
    let fy := fun j => key (y j)
    let fz := fun k => key (z k-a)
    let byCount := fun b => ((Finset.univ.filter (fun j => fy j=b)).card : ℝ)
    let bzCount := fun b => ((Finset.univ.filter (fun k => fz k=b)).card : ℝ)
    let prevCount := fun b => ((Finset.univ.filter (fun k => down (fz k)=b)).card : ℝ)
    (∀ i j k, a+d*x i+y j=z k ↔
      (fz k=fy j ∧ lo (z k-a)=lo (y j)+x i) ∨
      (down (fz k)=fy j ∧ lo (z k-a)=lo (y j)+x i-W)) ∧
    ∀ (s : ℝ), 0≤s →
      ∑ b ∈ Finset.univ.image fy, (min (byCount b*bzCount b) (s^2) +
        min (byCount b*prevCount b) (s^2)) ≤ s*(ny+nz) := by sorry
