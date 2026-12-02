-- Prove2me | solution 1 for NogoodColoring1137.Main.connector_forcing
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:14:05.499565+00:00
-- url     : https://prove2.me/submissions/4244e593-25bb-432a-82c6-e1aa13e48510

import Definitions.hex_1e.hex_7e.Def_NogoodColoring1137_Main_Folds

open NogoodColoring1137.Main

private theorem a179_combin_fold_forced :
    ∀ (a b c r : Color), a ≠ r → b ≠ r → Fold a b = some c → r = c := by
  decide

theorem solution {n t i : ℕ} (G : SimpleGraph (Fin n))
    (q z : ℕ → Fin n) (c : Fin n → Color) (C : Fin n → Color)
    (hchain : Connector G t q z) (hi : 1 ≤ i ∧ i ≤ t)
    (hproper : ∀ v w, G.Adj v w → C v ≠ C w)
    (hext : ∀ j, 1 ≤ j → j ≤ t → C (q j) = c (q j)) :
    ∀ a, FoldPrefix (fun j => c (q j)) i = some a → C (z i) = a := by
  have h : ∀ k, 1 ≤ k → k ≤ t →
      ∀ a, FoldPrefix (fun j => c (q j)) k = some a → C (z k) = a := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hkt a ha
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have hc : c (q 1) = a := by simpa only [FoldPrefix, Option.some.injEq] using ha
          rw [hchain.2.1, hext 1 (by omega) hkt, hc]
        | succ j =>
          simp only [FoldPrefix] at ha
          cases hp : FoldPrefix (fun j => c (q j)) (j + 1) with
          | none => simp [hp] at ha
          | some b =>
            simp only [hp, Option.bind_some] at ha
            have hpred := ih (j + 1) (by omega) (by omega) (by omega) b hp
            have hedges := hchain.2.2 (j + 2) (by omega) hkt
            apply a179_combin_fold_forced b (c (q (j + 2))) a (C (z (j + 2)))
            · rw [← hpred]
              apply hproper
              simpa using hedges.1
            · rw [← hext (j + 2) (by omega) hkt]
              exact hproper _ _ hedges.2
            · exact ha
  exact h i hi.1 hi.2
