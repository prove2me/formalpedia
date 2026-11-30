-- Prove2me | solution 1 for SphereOddDegree.one_lt_rank_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:37:41.774768+00:00
-- url     : https://prove2.me/submissions/8b146dae-0fe0-4976-87bf-70d665e16544

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_cast
  omega
end SphereOddDegree
