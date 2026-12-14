-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.lemma_2_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:18:20.834638+00:00
-- url     : https://prove2.me/submissions/fd436e2d-0107-49d7-8f34-983de63f245f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_97.hex_9e.Thm_CKKSPrecision_FourierUnits_log_index_real_units
import Theorems.hex_41.hex_cb.Thm_CKKSPrecision_FourierUnits_real_circular_class_number

open CKKSPrecision.FourierUnits

theorem solution (m : ℕ+) (hm : 2 < (m : ℕ)) (hp : IsPrimePow (m : ℕ))
    (S : Finset ℕ) (hS : IsRepresentatives m S) :
    (circularLattice m S).relIndex (unitLattice m S) = realClassNumber m := by
  exact (log_index_real_units m hm hp S ⟨1, hS.1⟩).trans (real_circular_class_number m hm hp)
