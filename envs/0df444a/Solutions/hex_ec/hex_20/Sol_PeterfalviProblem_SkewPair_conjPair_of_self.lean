-- Prove2me | solution 1 for PeterfalviProblem.SkewPair.conjPair_of_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:38:57.567148+00:00
-- url     : https://prove2.me/submissions/e2d3ba64-f725-4d54-802d-fd10c8166e61

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.SkewPair
theorem _root_.solution {A X Y : GaloisField p q} (h : SkewPair data e A A X Y)
    (hA : IsSquare A) (hA0 : A ≠ 0) :
    ConjPair data e (X * (A ^ e)⁻¹) (Y * (A ^ e)⁻¹) := by
  intro v hv hv0
  have g := h (A⁻¹ * v) (hA.inv.mul hv) (mul_ne_zero (inv_ne_zero hA0) hv0)
  rw [show A * (A⁻¹ * v) = v by rw [← mul_assoc, mul_inv_cancel₀ hA0, one_mul],
    show X * (A⁻¹ * v) ^ e = X * (A ^ e)⁻¹ * v ^ e by rw [mul_pow, inv_pow]; ring,
    show Y * (A⁻¹ * v) ^ e = Y * (A ^ e)⁻¹ * v ^ e by rw [mul_pow, inv_pow]; ring] at g
  exact g
end PeterfalviProblem.SkewPair
