-- Prove2me | solution 1 for OnlineSelfishLB.lqMech_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:32:12.03204+00:00
-- url     : https://prove2.me/submissions/41b4acbc-bedb-403a-8bc6-a3b609c20b2f

import Theorems.hex_f3.hex_f4.Thm_OnlineSelfishLB_lqMech_arrival_polytime
import Theorems.hex_d2.hex_6b.Thm_OnlineSelfishLB_lqMech_payment_polytime

open OnlineSelfishLB BlottoFPTAS.Main.BitRAM MeasureTheory

theorem lqPoly_bound_mono (C1 C2 K1 K2 : ℕ) (x : ENNReal) :
    (C1 : ENNReal) * (x + 1) ^ K1 ≤ ((C1 + C2 : ℕ) : ENNReal) * (x + 1) ^ (K1 + K2) := by
  gcongr
  · exact_mod_cast Nat.le_add_right C1 C2
  · exact le_add_self
  · exact Nat.le_add_right K1 K2

theorem lqPoly_bound_mono' (C1 C2 K1 K2 : ℕ) (x : ENNReal) :
    (C2 : ENNReal) * (x + 1) ^ K2 ≤ ((C1 + C2 : ℕ) : ENNReal) * (x + 1) ^ (K1 + K2) := by
  gcongr
  · exact_mod_cast Nat.le_add_left C2 C1
  · exact le_add_self
  · exact Nat.le_add_left K2 K1

theorem solution :
    ∀ (a d : ℕ), 1 ≤ d → d ≤ a → ∀ top : Bool,
      ∃ (Pa Pp : Program) (Ct K : ℕ),
        IsPolyTimeImpl (fun m => lqMech ((a : ℝ) / d) d top m) Pa Pp Ct K := by
  intro a d hd had top
  obtain ⟨Pa, C1, K1, hA⟩ := lqMech_arrival_polytime a d hd had top
  obtain ⟨Pp, C2, K2, hP⟩ := lqMech_payment_polytime a d hd had top
  refine ⟨Pa, Pp, C1 + C2, K1 + K2, fun m hm => ⟨?_, ?_⟩⟩
  · intro j b pre past hb hpre
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA m hm j b pre past hb hpre
    exact ⟨h1, h2, h3, h4, h5, h6.trans (lqPoly_bound_mono C1 C2 K1 K2 _)⟩
  · intro n b p hb hp
    obtain ⟨h1, h2, h3, h4⟩ := hP m hm n b p hb hp
    exact ⟨h1, h2, h3, h4.trans (lqPoly_bound_mono' C1 C2 K1 K2 _)⟩
