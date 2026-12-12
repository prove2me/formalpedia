-- Prove2me | solution 1 for NonAbelianSidonDichotomy.sp1_q8_prod_elem2_trivial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:59:09.352881+00:00
-- url     : https://prove2.me/submissions/23f54d12-71ba-4595-8f42-c93eb0358169

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {E : Type} (Eops : AbGroupOps E)
    (he2 : ∀ e : E, Eops.mul e e = Eops.one) :
    ∀ x y : Fin 8 × E,
      (prodOps q8Ops Eops.toGroupOps).mul x y ≠ (prodOps q8Ops Eops.toGroupOps).mul y x →
      (prodOps q8Ops Eops.toGroupOps).mul x x = (prodOps q8Ops Eops.toGroupOps).mul y y := by
  have key : ∀ a b : Fin 8, q8Ops.mul a b ≠ q8Ops.mul b a → q8Ops.mul a a = q8Ops.mul b b := by
    decide
  rintro ⟨a, e⟩ ⟨b, f⟩ h
  have hc : Eops.toGroupOps.mul e f = Eops.toGroupOps.mul f e := Eops.mul_comm e f
  have h' : q8Ops.mul a b ≠ q8Ops.mul b a := by
    intro h2
    apply h
    show (q8Ops.mul a b, Eops.toGroupOps.mul e f) = (q8Ops.mul b a, Eops.toGroupOps.mul f e)
    rw [h2, hc]
  have := key a b h'
  show (q8Ops.mul a a, Eops.toGroupOps.mul e e) = (q8Ops.mul b b, Eops.toGroupOps.mul f f)
  rw [this]
  have h1 : Eops.toGroupOps.mul e e = Eops.one := he2 e
  have h2 : Eops.toGroupOps.mul f f = Eops.one := he2 f
  rw [h1, h2]
