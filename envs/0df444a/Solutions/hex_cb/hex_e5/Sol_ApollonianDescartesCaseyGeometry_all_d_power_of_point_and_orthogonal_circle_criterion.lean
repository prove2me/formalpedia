-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.all_d_power_of_point_and_orthogonal_circle_criterion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:02:07.880871+00:00
-- url     : https://prove2.me/submissions/283fbf69-11a1-4ca5-a470-434dd73c1f01

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry
theorem solution
    (P A B : Nat → Int) (r r2 : Int) (d : Nat) :
    let dPA := sum1 (fun i => (P i - A i) ^ 2) d;
    let dPB := sum1 (fun i => (P i - B i) ^ 2) d;
    let dAB := sum1 (fun i => (A i - B i) ^ 2) d;
    let d2PM := sum1 (fun i => (2 * P i - A i - B i) ^ 2) d;
    2 * (dPA + dPB) = d2PM + dAB ∧
    2 * ((dPA - r ^ 2) + (dPB - r ^ 2)) = (d2PM - 4 * r ^ 2) + dAB ∧
    (dPA = r ^ 2 + r2 ^ 2 ↔ dPA - r ^ 2 = r2 ^ 2) ∧
    (dPA = r ^ 2 + r2 ^ 2 ↔ dPA - r2 ^ 2 = r ^ 2) := by
  intro dPA dPB dAB d2PM
  have key : ∀ n : Nat, 2 * (sum1 (fun i => (P i - A i) ^ 2) n + sum1 (fun i => (P i - B i) ^ 2) n)
      = sum1 (fun i => (2 * P i - A i - B i) ^ 2) n + sum1 (fun i => (A i - B i) ^ 2) n := by
    intro n
    induction n with
    | zero => simp [sum1]
    | succ n ih =>
      simp only [sum1]
      grind
  have k := key d
  refine ⟨k, ?_, ?_, ?_⟩
  · grind
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega
