-- Prove2me | solution 1 for P05_NonaffineTwist
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:37:57.778266+00:00
-- url     : https://prove2.me/submissions/7753f70e-fdc5-4248-9175-1256a6304a94

import Definitions.hex_ee.hex_4f.Def_P05_NonaffineTwistModel

namespace P05

theorem involution : ∀ x, twist (twist x) = x := by decide

theorem injective (x y : Fin 8) (h : twist x = twist y) : x = y :=
  (involution x).symm.trans ((congrArg twist h).trans (involution y))

theorem surjective (y : Fin 8) : ∃ x, twist x = y :=
  ⟨twist y, involution y⟩

theorem pairs : ∀ x, twist (partner x) = partner (twist x) := by decide

theorem rectangle_failure :
    (twist 6).val ≠ (twist 0).val ^^^ (twist 2).val ^^^ (twist 4).val := by decide

theorem excludes_affine_xor : ¬ AffineXor twist :=
  fun h => rectangle_failure (h 2 4 6 (by decide))

end P05

theorem solution : P05.Statement :=
  ⟨P05.involution, P05.injective, P05.surjective, P05.pairs,
    P05.rectangle_failure, P05.excludes_affine_xor⟩
