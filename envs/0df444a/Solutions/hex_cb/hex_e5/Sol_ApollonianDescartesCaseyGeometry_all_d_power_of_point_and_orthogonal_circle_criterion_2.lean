-- Prove2me | solution 2 for ApollonianDescartesCaseyGeometry.all_d_power_of_point_and_orthogonal_circle_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:49:53.721586+00:00
-- url     : https://prove2.me/submissions/18ef35da-ee9c-4621-a6ac-b4a299c5b694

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
  dsimp only
  have hid : ∀ m : Nat,
      2 * (sum1 (fun i => (P i - A i) ^ 2) m + sum1 (fun i => (P i - B i) ^ 2) m)
        = sum1 (fun i => (2 * P i - A i - B i) ^ 2) m + sum1 (fun i => (A i - B i) ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ k ihk => rw [sum1, sum1, sum1, sum1]; grind
  exact ⟨hid d, by have h := hid d; omega, by omega, by omega⟩
