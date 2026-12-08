-- Prove2me | solution 1 for DiscreteLogCore.sl2_det_mul_and_inv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:13:38.661808+00:00
-- url     : https://prove2.me/submissions/5fe7398c-deb0-47c2-ba77-6dc165f6caec

import Definitions.hex_47.hex_08.Def_DiscreteLogCore_9V5R3K

open DiscreteLogCore

theorem solution (a b c d e f g h : Int) :
    (det2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
      det2 a b c d * det2 e f g h) ∧
    (det2 a b c d = 1 →
      a * d + b * (-c) = 1 ∧ a * (-b) + b * a = 0 ∧
      c * d + d * (-c) = 0 ∧ c * (-b) + d * a = 1) := by
  have h4 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := by
    intro p q r s
    calc (p * q) * (r * s) = p * (q * (r * s)) := Int.mul_assoc _ _ _
      _ = p * ((q * r) * s) := by rw [Int.mul_assoc q r s]
      _ = p * ((r * q) * s) := by rw [Int.mul_comm q r]
      _ = p * (r * (q * s)) := by rw [Int.mul_assoc r q s]
      _ = (p * r) * (q * s) := (Int.mul_assoc _ _ _).symm
  constructor
  · unfold det2
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [h4 a e c f, h4 a e d h, h4 b g c f, h4 b g d h]
    rw [h4 a f c e, h4 a f d g, h4 b h c e, h4 b h d g]
    have c1 : a * c * (e * f) = a * c * (f * e) := by rw [Int.mul_comm e f]
    have c2 : b * d * (g * h) = b * d * (h * g) := by rw [Int.mul_comm g h]
    have c3 : b * c * (g * f) = b * c * (f * g) := by rw [Int.mul_comm g f]
    have c4 : a * d * (e * h) = a * d * (e * h) := rfl
    have c5 : b * c * (h * e) = b * c * (e * h) := by rw [Int.mul_comm h e]
    have c6 : a * d * (f * g) = a * d * (f * g) := rfl
    rw [c1, c2, c3, c5]
    omega
  · intro hdet
    unfold det2 at hdet
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.mul_neg]; omega
    · rw [Int.mul_neg, Int.mul_comm b a]; omega
    · rw [Int.mul_neg, Int.mul_comm d c]; omega
    · rw [Int.mul_neg, Int.mul_comm c b, Int.mul_comm d a]; omega
