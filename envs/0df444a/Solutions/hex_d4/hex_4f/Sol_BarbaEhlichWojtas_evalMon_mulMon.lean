-- Prove2me | solution 1 for BarbaEhlichWojtas.evalMon_mulMon
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:49:37.053127+00:00
-- url     : https://prove2.me/submissions/f58d417b-ddad-4bfb-9c29-e9501cfbbaa1

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_df.hex_5d.Thm_BarbaEhlichWojtas_mul4_swap

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  simp only [evalMon, mulMon, Int.pow_add]
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1) * (env 2 ^ a2)) (env 3 ^ a3)
                  ((env 0 ^ b0) * (env 1 ^ b1) * (env 2 ^ b2)) (env 3 ^ b3)]
  congr 1
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1)) (env 2 ^ a2)
                  ((env 0 ^ b0) * (env 1 ^ b1)) (env 2 ^ b2)]
  congr 1
  rw [← mul4_swap (env 0 ^ a0) (env 1 ^ a1) (env 0 ^ b0) (env 1 ^ b1)]
