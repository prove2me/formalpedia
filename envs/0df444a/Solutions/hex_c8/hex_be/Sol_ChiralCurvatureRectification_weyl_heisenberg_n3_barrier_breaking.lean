-- Prove2me | solution 1 for ChiralCurvatureRectification.weyl_heisenberg_n3_barrier_breaking
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:58:03.053516+00:00
-- url     : https://prove2.me/submissions/3e1eba7c-0ca7-4d57-8d59-91e6e8d32ede

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution :
    (∀ i j : Fin 8, rCert i j = ZOmega.conj (rCert j i)) ∧
    (∀ i : Fin 8, (rCert i i).b = 0 ∧ (rCert i i).a > 0) ∧
    (∀ i j : Fin 8, i.val < j.val →
      (rCert i i).a * (rCert j j).a > 49 * ZOmega.normSq (rCert i j)) ∧
    (18472 * 3965 = 9236 * (305 * 26) ∧ 9236 > 2 * 3965) := by
  decide +kernel
