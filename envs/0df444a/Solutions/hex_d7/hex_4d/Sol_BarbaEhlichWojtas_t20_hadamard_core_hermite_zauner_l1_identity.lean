-- Prove2me | solution 1 for BarbaEhlichWojtas.t20_hadamard_core_hermite_zauner_l1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:52:35.607329+00:00
-- url     : https://prove2.me/submissions/63d0e478-7284-4fef-a075-fb7511a04f33

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_d1.hex_59.Thm_BarbaEhlichWojtas_poly_close

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (r : Int) :
    let s := r * r
    let N := 4 * s - 1
    (2 * s - 1) * (r * (2 * r - 1)) + 2 * s * (2 * s + r - 1)
    = r * (1 + (N - 1) * (2 * r)) := by
  intro s N
  dsimp only [s, N]
  apply poly_close r 0 0 0
    (.add (.mul (.sub (.mul (.const 2) (.mul (.var 0) (.var 0))) (.const 1))
                (.mul (.var 0) (.sub (.mul (.const 2) (.var 0)) (.const 1))))
          (.mul (.mul (.const 2) (.mul (.var 0) (.var 0)))
                (.sub (.add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.var 0)) (.const 1))))
    (.mul (.var 0) (.add (.const 1) (.mul (.sub (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1)) (.const 1))
                                          (.mul (.const 2) (.var 0))))) <;> rfl
