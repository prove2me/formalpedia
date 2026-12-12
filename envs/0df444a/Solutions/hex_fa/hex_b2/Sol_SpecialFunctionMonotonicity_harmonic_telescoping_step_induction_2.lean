-- Prove2me | solution 2 for SpecialFunctionMonotonicity.harmonic_telescoping_step_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:53:00.151144+00:00
-- url     : https://prove2.me/submissions/0772a32d-66cc-4e6b-a849-283cc1b3a4f6

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (f : Nat → Int) :
    ∀ n : Nat,
      telescopeStepSum f n = f 0 - f n ∧
      ((∀ k, k < n → 0 < f k - f (k + 1)) → 1 ≤ n → f n < f 0)
  | 0 => ⟨by simp [telescopeStepSum], fun _ h => by omega⟩
  | n + 1 => by
    have ih := solution f n
    have hid : telescopeStepSum f (n + 1) = f 0 - f (n + 1) := by
      simp only [telescopeStepSum]
      rw [ih.1]; grind
    refine ⟨hid, fun hpos _ => ?_⟩
    have hlast : 0 < f n - f (n + 1) := hpos n (by omega)
    cases n with
    | zero => omega
    | succ n' =>
      have hprev := ih.2 (fun k hk => hpos k (by omega)) (by omega)
      omega
