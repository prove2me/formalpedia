-- Prove2me | solution 1 for P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:03:51.406282+00:00
-- url     : https://prove2.me/submissions/c8af64a9-1cd0-44f8-9744-47176cfa074e

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Mathlib.Tactic


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem _root_.solution {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ k).toOrderHom x : ℕ) = if x.val < k.val then x.val else x.val + 1  := by
  show ((k.succAbove x : Fin (n+2)) : ℕ) = _
  unfold Fin.succAbove
  split
  · rename_i h
    rw [Fin.lt_def] at h
    simp only [Fin.val_castSucc] at h ⊢
    rw [if_pos h]
  · rename_i h
    rw [Fin.lt_def] at h
    simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
    rw [if_neg h]



