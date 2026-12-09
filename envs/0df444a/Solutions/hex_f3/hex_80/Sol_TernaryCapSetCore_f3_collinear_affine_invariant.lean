-- Prove2me | solution 1 for TernaryCapSetCore.f3_collinear_affine_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:03:19.244775+00:00
-- url     : https://prove2.me/submissions/7b00e5d8-b98c-4176-a68b-f3531e550e21

import Definitions.hex_29.hex_11.Def_TernaryCapSetCore_90ATV1

open TernaryCapSetCore

theorem solution {d : Nat} (c : Int) (t x y z : Fin d → Int)
    (hcol : ∀ i : Fin d, (x i + y i + z i) % 3 = 0) :
    ∀ i : Fin d, ((c * x i + t i) + (c * y i + t i) + (c * z i + t i)) % 3 = 0 := by
  intro i
  have hsum : (c * x i + t i) + (c * y i + t i) + (c * z i + t i) =
      c * (x i + y i + z i) + 3 * t i := by
    rw [Int.mul_add, Int.mul_add]; omega
  rw [hsum]
  have hdiv : ∃ q : Int, x i + y i + z i = 3 * q := by
    refine ⟨(x i + y i + z i) / 3, ?_⟩
    have := Int.mul_ediv_add_emod (x i + y i + z i) 3
    have hi := hcol i
    omega
  rcases hdiv with ⟨q, hq⟩
  rw [hq]
  have h3 : c * (3 * q) + 3 * t i = 3 * (c * q + t i) := by
    rw [Int.mul_add, ← Int.mul_assoc c 3 q, Int.mul_comm c 3, Int.mul_assoc 3 c q]
  rw [h3]
  exact Int.mul_emod_right 3 (c * q + t i)
