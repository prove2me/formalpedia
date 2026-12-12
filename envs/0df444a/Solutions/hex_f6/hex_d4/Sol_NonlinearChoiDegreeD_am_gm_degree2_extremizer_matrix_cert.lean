-- Prove2me | solution 1 for NonlinearChoiDegreeD.am_gm_degree2_extremizer_matrix_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:16:50.851178+00:00
-- url     : https://prove2.me/submissions/db371798-dda5-4647-9e53-042e9134bbb9

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    extM ⟨0, by decide⟩ ⟨0, by decide⟩ = (1, 0) ∧
    extM ⟨0, by decide⟩ ⟨1, by decide⟩ = (0, 0) ∧
    extM ⟨1, by decide⟩ ⟨1, by decide⟩ = (3, 0) ∧
    extM ⟨0, by decide⟩ ⟨2, by decide⟩ = (0, 0) ∧
    extM ⟨0, by decide⟩ ⟨3, by decide⟩ = (0, 1) ∧
    extM ⟨1, by decide⟩ ⟨2, by decide⟩ = (0, -1) ∧
    extM ⟨1, by decide⟩ ⟨3, by decide⟩ = (0, 0) ∧
    extM ⟨2, by decide⟩ ⟨2, by decide⟩ = (1, 0) ∧
    extM ⟨3, by decide⟩ ⟨3, by decide⟩ = (3, 0) ∧
    z3Add (extM ⟨0, by decide⟩ ⟨2, by decide⟩) (extM ⟨1, by decide⟩ ⟨3, by decide⟩) = (0, 0) ∧
    extBlockMul ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = (-3, 0) ∧
    extBlockMul ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = (0, 0) ∧
    extBlockMul ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = (0, 0) ∧
    extBlockMul ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = (-3, 0) ∧
    (let trA := (z3Add (extM ⟨0, by decide⟩ ⟨0, by decide⟩) (extM ⟨1, by decide⟩ ⟨1, by decide⟩)).1
     let a2_00 := (extBlockMul ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).1
     let b2_00 := (extBlockMul ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).1
     trA * trA + 8 * (a2_00 + b2_00) = 0 ∧
     ∀ p q : Int, q > 0 → 8 * p < q →
       p * (trA * trA) + q * (a2_00 + b2_00) < 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro p q hq hlt
  have h1 : (z3Add (extM ⟨0, by decide⟩ ⟨0, by decide⟩) (extM ⟨1, by decide⟩ ⟨1, by decide⟩)).1 = 4 := by decide
  have h2 : (extBlockMul ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).1 = 1 := by decide
  have h3 : (extBlockMul ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).1 = -3 := by decide
  rw [h1, h2, h3]
  omega
