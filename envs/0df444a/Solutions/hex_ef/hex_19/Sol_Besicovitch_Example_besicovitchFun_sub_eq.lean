-- Prove2me | solution 1 for Besicovitch.Example.besicovitchFun_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:59.530124+00:00
-- url     : https://prove2.me/submissions/b9cb809f-aefc-49ba-b969-4ae3c179ff37

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_56.hex_95.Thm_Besicovitch_Example_summable_squareWave

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (x y : ℝ) :
    besicovitchFun x - besicovitchFun y =
      (∑ m ∈ range n, (squareWave (m + 1) x - squareWave (m + 1) y)) +
        ∑' m : ℕ, (squareWave (n + 1 + m) x - squareWave (n + 1 + m) y) := by
  have hx := summable_squareWave x
  have hy := summable_squareWave y
  have h1 : besicovitchFun x - besicovitchFun y =
      ∑' m : ℕ, (squareWave (m + 1) x - squareWave (m + 1) y) := by
    unfold besicovitchFun
    exact (hx.tsum_sub hy).symm
  have h2 : ∑' m : ℕ, (squareWave (m + 1) x - squareWave (m + 1) y) =
      (∑ m ∈ range n, (squareWave (m + 1) x - squareWave (m + 1) y)) +
        ∑' m : ℕ, (squareWave (m + n + 1) x - squareWave (m + n + 1) y) :=
    ((hx.sub hy).sum_add_tsum_nat_add n).symm
  have h3 : ∑' m : ℕ, (squareWave (m + n + 1) x - squareWave (m + n + 1) y) =
      ∑' m : ℕ, (squareWave (n + 1 + m) x - squareWave (n + 1 + m) y) :=
    tsum_congr fun m ↦ by rw [show m + n + 1 = n + 1 + m by ring]
  rw [h1, h2, h3]
end Besicovitch.Example
