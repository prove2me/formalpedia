-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.all_d_apollonius_orthogonal_circle_pencil
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:15:35.075551+00:00
-- url     : https://prove2.me/submissions/4db1a283-62fd-4aaf-b5a9-35ca896ee746

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution
    (A B C0 : Nat → Int) (k : Int) (d : Nat) :
    let dAB := sum1 (fun i => (A i - B i) ^ 2) d;
    let dCA := sum1 (fun i => (C0 i - A i) ^ 2) d;
    let dCB := sum1 (fun i => (C0 i - B i) ^ 2) d;
    let orth := sum1 (fun i => ((A i - k ^ 2 * B i) - (1 - k ^ 2) * C0 i) ^ 2) d
        - k ^ 2 * dAB - (1 - k ^ 2) ^ 2 * dCA;
    orth = -k ^ 2 * (1 - k ^ 2) * (dCB - dCA) ∧
    (dCA = dCB → orth = 0) := by
  dsimp only
  have hid : ∀ m : Nat,
      sum1 (fun i => ((A i - k ^ 2 * B i) - (1 - k ^ 2) * C0 i) ^ 2) m
        - k ^ 2 * sum1 (fun i => (A i - B i) ^ 2) m
        - (1 - k ^ 2) ^ 2 * sum1 (fun i => (C0 i - A i) ^ 2) m
      = -k ^ 2 * (1 - k ^ 2) * (sum1 (fun i => (C0 i - B i) ^ 2) m - sum1 (fun i => (C0 i - A i) ^ 2) m) := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1]; grind
  refine ⟨hid d, ?_⟩
  intro heq; rw [hid d, heq]; grind
