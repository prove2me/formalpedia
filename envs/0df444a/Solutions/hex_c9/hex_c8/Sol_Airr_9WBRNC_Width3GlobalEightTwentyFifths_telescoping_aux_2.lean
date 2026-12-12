-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:49:36.10685+00:00
-- url     : https://prove2.me/submissions/601ceb2a-383e-4009-91d0-9569d530d9c2

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution
    (F1 : Int → Int) (F2 : Int → Prop) (A_min S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int)
    (hg : ∀ k, g k ≤ g (k + 1)) :
    ∀ (K : Nat) (A : Int),
      A_min ≤ A → A ≤ g K → F1 A ≤ 0 →
      (A_min ≤ g 0 → F2 (S - g 0)) →
      (A_min ≤ g K → F2 (S - A_min)) →
      (∀ k, k < K → A_min ≤ g (k + 1) → F1 (g k) ≤ 0 → F2 (S - g (k + 1))) →
      F2 (S - A) := by
  intro K
  induction K with
  | zero =>
    intro A hmin hle _ hba hbb _
    have hmin0 : A_min ≤ g 0 := Int.le_trans hmin hle
    exact hconc (S - g 0) (S - A_min) (S - A) (by omega) (by omega) (hba hmin0) (hbb hmin0)
  | succ k ih =>
    intro A hmin hle hF1 hba hbb hstep
    if hAk : A ≤ g k then
      have hgk : g k ≤ g (k + 1) := hg k
      exact ih A hmin hAk hF1 hba
        (fun hmk => hbb (Int.le_trans hmk hgk))
        (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    else
      have hgkA : g k ≤ A := by omega
      have hF1k : F1 (g k) ≤ 0 := Int.le_trans (hmono (g k) A hgkA) hF1
      have hmin_k1 : A_min ≤ g (k + 1) := Int.le_trans hmin hle
      have hF2_lo : F2 (S - g (k + 1)) := hstep k (Nat.lt_succ_self k) hmin_k1 hF1k
      if hmin_k : A_min ≤ g k then
        have hF2_hi : F2 (S - g k) :=
          ih (g k) hmin_k (Int.le_refl (g k)) hF1k hba
            (fun _ => hbb hmin_k1)
            (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
        exact hconc (S - g (k + 1)) (S - g k) (S - A) (by omega) (by omega) hF2_lo hF2_hi
      else
        have hF2_hi : F2 (S - A_min) := hbb hmin_k1
        exact hconc (S - g (k + 1)) (S - A_min) (S - A) (by omega) (by omega) hF2_lo hF2_hi
