-- Prove2me | solution 2 for NonAbelianSidonDichotomy.sp1_q8_prod_elem2_trivial
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:02:25.037168+00:00
-- url     : https://prove2.me/submissions/09e245ee-15e8-4feb-a475-bff76b434187

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_55.hex_b7.Thm_NonAbelianSidonDichotomy_q8_noncomm_same_sq

open NonAbelianSidonDichotomy

theorem solution {E : Type} (Eops : AbGroupOps E)
    (he2 : ∀ e : E, Eops.mul e e = Eops.one) :
    ∀ x y : Fin 8 × E,
      (prodOps q8Ops Eops.toGroupOps).mul x y ≠ (prodOps q8Ops Eops.toGroupOps).mul y x →
      (prodOps q8Ops Eops.toGroupOps).mul x x = (prodOps q8Ops Eops.toGroupOps).mul y y := by
  intro ⟨q1, e1⟩ ⟨q2, e2⟩ hnc
  have hqnc : q8Ops.mul q1 q2 ≠ q8Ops.mul q2 q1 := by
    intro hq
    apply hnc
    simp only [prodOps, hq, Eops.mul_comm e1 e2]
  have hqsq : q8Ops.mul q1 q1 = q8Ops.mul q2 q2 := q8_noncomm_same_sq q1 q2 hqnc
  simp only [prodOps, hqsq, he2 e1, he2 e2]
