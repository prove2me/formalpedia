-- Prove2me | solution 1 for TreeCoverHarmonicSharp.bGridAux_spec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:08:20.772006+00:00
-- url     : https://prove2.me/submissions/6cb37f37-c6c4-4997-812e-2e95e87e26d0

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (m fuel s : Nat) (hm : 1 ≤ m)
    (hfuel : 2 * m + 2 ≤ s + fuel)
    (hprev : ∀ t, t < s → (t / 2) * ((t + 1) / 2) < m) :
    1 ≤ bGridAux m fuel s ∧
    ((bGridAux m fuel s - 1) / 2) * (bGridAux m fuel s / 2) < m ∧
    (bGridAux m fuel s / 2) * ((bGridAux m fuel s + 1) / 2) ≥ m := by
  induction fuel generalizing s with
  | zero =>
    have hcontra := hprev (2 * m + 1) (by omega)
    have hd1 : (2 * m + 1) / 2 = m := by omega
    have hd2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hd1, hd2] at hcontra
    have hge : m ≤ m * (m + 1) := by
      have : m * 1 ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
      omega
    omega
  | succ f ih =>
    unfold bGridAux
    by_cases hcond : (s / 2) * ((s + 1) / 2) ≥ m
    · simp only [hcond, ↓reduceIte]
      have hs1 : 1 ≤ s := by
        cases s with
        | zero => simp at hcond; omega
        | succ _ => omega
      refine ⟨hs1, ?_, trivial⟩
      have hp := hprev (s - 1) (by omega)
      have heq : (s - 1 + 1) / 2 = s / 2 := by omega
      rw [heq] at hp
      exact hp
    · simp only [hcond, ↓reduceIte]
      apply ih (s + 1) (by omega)
      intro t ht
      by_cases heq : t = s
      · subst heq; omega
      · exact hprev t (by omega)
