-- Prove2me | solution 1 for dist_successive_projections
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:41.410191+00:00
-- url     : https://prove2.me/submissions/9e4efb3e-f9a3-46ae-be72-1b3ac5c40215

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_8b.hex_70.Thm_dyadicScale_succ
import Theorems.hex_3e.hex_53.Thm_dist_projectToNet_le

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (htk : (dn.nets k).Nonempty) (htk1 : (dn.nets (k + 1)).Nonempty)
    {x : A} (hx : x ∈ s) :
    dist (projectToNet dn k htk x) (projectToNet dn (k + 1) htk1 x) ≤ 3 / 2 * dyadicScale D k :=
  calc dist (projectToNet dn k htk x) (projectToNet dn (k + 1) htk1 x)
    _ ≤ dist (projectToNet dn k htk x) x + dist x (projectToNet dn (k + 1) htk1 x) :=
        dist_triangle _ _ _
    _ = dist x (projectToNet dn k htk x) + dist x (projectToNet dn (k + 1) htk1 x) := by
        rw [dist_comm (projectToNet dn k htk x) x]
    _ ≤ dyadicScale D k + dyadicScale D (k + 1) :=
        add_le_add (dist_projectToNet_le dn k htk hx) (dist_projectToNet_le dn (k + 1) htk1 hx)
    _ = dyadicScale D k + dyadicScale D k / 2 := by rw [dyadicScale_succ]
    _ = 3 / 2 * dyadicScale D k := by ring
