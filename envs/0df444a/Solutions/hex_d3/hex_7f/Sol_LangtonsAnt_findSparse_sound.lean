-- Prove2me | solution 1 for LangtonsAnt.findSparse_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:23.58886+00:00
-- url     : https://prove2.me/submissions/fe25aa3a-d06d-4b59-9ac0-3f6d1bf2e625

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution : ∀ (fuel : Nat) (c : CSt) (prev : Option Drift) (streak : Nat) (w : Drift),
    findSparse fuel c prev streak = some w → ∃ D R, HighwayCert P w.vec R (run (P * D) c.abs)
| 0, _, _, _, _, h => by simp [findSparse] at h
  | fuel + 1, c, prev, streak, w, h => by
    -- whatever the next state is called, it is the state after the block
    have next : ∀ (c' : CSt) prev' streak', c'.abs = run P c.abs →
        findSparse fuel c' prev' streak' = some w →
        ∃ D R, HighwayCert P w.vec R (run (P * D) c.abs) := by
      intro c' prev' streak' hc' h'
      obtain ⟨D, R, hc⟩ := solution fuel c' prev' streak' w h'
      refine ⟨D + 1, R, ?_⟩
      rw [hc', ← run_add] at hc
      have e2 : P + P * D = P * (D + 1) := by rw [Nat.mul_succ]; omega
      rw [e2] at hc
      exact hc
    unfold findSparse at h
    by_cases htest : (prev.isSome && testNow (streak + 1)) = true
    · rw [if_pos htest] at h
      cases hd : driftFrom c.pos c.dir (mkBlock c).c' with
      | none =>
        rw [hd] at h
        exact next _ none 0 (mkBlock_ok c).stop h
      | some w' =>
        rw [hd] at h
        dsimp only at h
        by_cases ht : (decide (prev = some w') && certChk w' (mkBlock c) (stripOf w' (mkBlock c).ps)) = true
        · rw [if_pos ht] at h
          have ew : w' = w := Option.some.inj h
          rw [Bool.and_eq_true] at ht
          subst ew
          exact ⟨0, _, certChk_sound (mkBlock_ok c) ht.2⟩
        · rw [if_neg ht] at h
          exact next _ (some w') _ (mkBlock_ok c).stop h
    · rw [if_neg htest] at h
      cases hd : driftFrom c.pos c.dir (crunFast P c) with
      | none =>
        rw [hd] at h
        exact next _ none 0 (abs_crunFast P c) h
      | some w' =>
        rw [hd] at h
        exact next _ (some w') _ (abs_crunFast P c) h
