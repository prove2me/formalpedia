-- Prove2me | solution 1 for RleRelaxationV3.simplex_rayleigh_uniqueness_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:01:15.628092+00:00
-- url     : https://prove2.me/submissions/f0952499-39fe-4ffb-90ea-66bcf0d85d15

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem aux_lem (x1 x2 x3 D num den : Int)
    (hsum : 34 * (x1 + x2 + x3) = 25 * D)
    (hnum : num = 25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1))
    (hden : den = 25 * (D * D)) :
    225 * den ≤ 1156 * num ∧
    (225 * den = 1156 * num → 102 * x1 = 25 * D ∧ 102 * x2 = 25 * D ∧ 102 * x3 = 25 * D) := by
  have h2 : (25 * D) * (25 * D) = (34 * (x1 + x2 + x3)) * (34 * (x1 + x2 + x3)) := by rw [hsum]
  have key : 3 * (1156 * num - 225 * den) =
      27744 * ((x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1)) := by
    subst hnum hden; grind
  have sq : ∀ t : Int, 0 ≤ t * t := fun t => by
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have a := sq (x1 - x2)
  have b := sq (x2 - x3)
  have c := sq (x3 - x1)
  refine ⟨by omega, fun h => ?_⟩
  have a0 : (x1 - x2) * (x1 - x2) = 0 := by omega
  have b0 : (x2 - x3) * (x2 - x3) = 0 := by omega
  have a1 := Int.mul_eq_zero.mp a0
  have b1 := Int.mul_eq_zero.mp b0
  have e1 : x1 = x2 := by omega
  have e2 : x2 = x3 := by omega
  subst e1; subst e2
  omega

theorem solution (p1 p2 p3 : Q)
    (hsum : qEq (qAdd (qAdd p1 p2) p3) ⟨25, 34, by decide⟩) :
    qLe ⟨225, 1156, by decide⟩ (simplexRayleighNum p1 p2 p3) ∧
    (qEq ⟨225, 1156, by decide⟩ (simplexRayleighNum p1 p2 p3) →
      qEq p1 ⟨25, 102, by decide⟩ ∧ qEq p2 ⟨25, 102, by decide⟩ ∧ qEq p3 ⟨25, 102, by decide⟩) := by
  have h : 34 * (p1.num * p2.den * p3.den + p2.num * p1.den * p3.den + p3.num * p1.den * p2.den)
      = 25 * ((p1.den:Int) * p2.den * p3.den) := by
    unfold qEq qAdd at hsum
    simp only [Int.natCast_mul] at hsum
    grind
  have key := aux_lem (p1.num * p2.den * p3.den) (p2.num * p1.den * p3.den) (p3.num * p1.den * p2.den)
    ((p1.den:Int) * p2.den * p3.den) _ _ h rfl rfl
  have hd1 : (0:Int) < p1.den := by have := p1.hden; omega
  have hd2 : (0:Int) < p2.den := by have := p2.hden; omega
  have hd3 : (0:Int) < p3.den := by have := p3.hden; omega
  unfold qLe qEq simplexRayleighNum at *
  simp only [Int.natCast_mul] at *
  have hp : (0:Int) < (p2.den:Int) * p3.den := Int.mul_pos hd2 hd3
  have hq : (0:Int) < (p1.den:Int) * p3.den := Int.mul_pos hd1 hd3
  have hr : (0:Int) < (p1.den:Int) * p2.den := Int.mul_pos hd1 hd2
  refine ⟨by grind, fun he => ?_⟩
  obtain ⟨e1, e2, e3⟩ := key.2 (by grind)
  refine ⟨?_, ?_, ?_⟩
  · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp)
    grind
  · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hq)
    grind
  · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hr)
    grind
