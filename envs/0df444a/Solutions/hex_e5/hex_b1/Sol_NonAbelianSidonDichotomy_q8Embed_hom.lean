-- Prove2me | solution 1 for NonAbelianSidonDichotomy.q8Embed_hom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:01:29.191359+00:00
-- url     : https://prove2.me/submissions/a4007faa-f0b6-40e2-b1d6-e2ba1b3da57d

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_bf.hex_20.Thm_NonAbelianSidonDichotomy_fin8_cases

open NonAbelianSidonDichotomy

theorem solution {G : Type} (Gops : GroupOps G) (i j : G)
    (hc_cent : IsCentral Gops (Gops.mul i i))
    (hc2 : Gops.mul (Gops.mul i i) (Gops.mul i i) = Gops.one)
    (hj2 : Gops.mul j j = Gops.mul i i)
    (hk2 : Gops.mul (Gops.mul i j) (Gops.mul i j) = Gops.mul i i)
    (hji : Gops.mul j i = Gops.mul (Gops.mul i j) (Gops.mul i i))
    (hik : Gops.mul i (Gops.mul i j) = Gops.mul j (Gops.mul i i))
    (hki : Gops.mul (Gops.mul i j) i = j)
    (hjk : Gops.mul j (Gops.mul i j) = i)
    (hkj : Gops.mul (Gops.mul i j) j = Gops.mul i (Gops.mul i i)) :
    ∀ a b : Fin 8,
      q8Embed Gops i j (q8Ops.mul a b) = Gops.mul (q8Embed Gops i j a) (q8Embed Gops i j b) := by
  have hbase : ∀ x y : G, Gops.mul (Gops.mul x (Gops.mul i i)) y = Gops.mul (Gops.mul x y) (Gops.mul i i) := by
    intro x y; rw [Gops.mul_assoc, hc_cent y, ← Gops.mul_assoc]
  have hrbase : ∀ x y : G, Gops.mul x (Gops.mul y (Gops.mul i i)) = Gops.mul (Gops.mul x y) (Gops.mul i i) := by
    intro x y; rw [← Gops.mul_assoc]
  have hcc : ∀ x : G, Gops.mul (Gops.mul x (Gops.mul i i)) (Gops.mul i i) = x := by
    intro x; rw [Gops.mul_assoc, hc2, Gops.mul_one]
  have hcx : ∀ x : G, Gops.mul (Gops.mul i i) x = Gops.mul x (Gops.mul i i) := hc_cent
  have hstep : ∀ a b : Fin 8,
      q8Embed Gops i j (q8Ops.mul a b) = Gops.mul (q8Embed Gops i j a) (q8Embed Gops i j b) := by
    refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (try simp only [q8Ops, q8Mul, q8Embed, Gops.one_mul, Gops.mul_one,
      hbase, hrbase, hcc, hc2, hj2, hk2, hji, hik, hki, hjk, hkj, hcx]) <;>
    rfl
  exact hstep
