-- Prove2me | solution 1 for P2M_telescoping_bound__fde692fea840
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:36.112517+00:00
-- url     : https://prove2.me/submissions/7e3cb654-f457-4783-9820-f5a662126dc5

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_8b.hex_70.Thm_dyadicScale_succ
import Theorems.hex_04.hex_0a.Thm_telescoping_bound

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {D : ℝ} (k : ℕ)
    {x y_k : A} (hy_k_near : dist x y_k ≤ dyadicScale D k)
    {y_k1 : A} (hy_k1_near : dist x y_k1 ≤ dyadicScale D (k + 1)) :
    dist y_k y_k1 ≤ 3 / 2 * dyadicScale D k :=
  calc dist y_k y_k1
    _ ≤ dyadicScale D k + dyadicScale D (k + 1) :=
        telescoping_bound k hy_k_near hy_k1_near
    _ = dyadicScale D k + dyadicScale D k / 2 := by rw [dyadicScale_succ]
    _ = 3 / 2 * dyadicScale D k := by ring
