-- Prove2me | solution 2 for PositivityTheory.ThKEst.Sq.exists_initial
-- status  : ACCEPTED   (prove)
-- author  : @henry
-- created : 2026-12-04T13:24:52.787639+00:00
-- url     : https://prove2.me/submissions/1e743d4c-cf75-497e-8665-6e916601dec1

import Mathlib

theorem solution {q : ℕ} (P : Fin q → Prop) (hP : ∀ i i', i ≤ i' → P i' → P i) :
    ∃ k ≤ q, ∀ i, P i ↔ i.val < k := by
  induction q with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ q ih =>
      by_cases hlast : P (Fin.last q)
      · refine ⟨q + 1, le_rfl, ?_⟩
        intro i
        have hi : P i := hP i (Fin.last q) (Fin.le_last i) hlast
        have hlt : i.val < q + 1 := i.isLt
        simp [hi, hlt]
      · have hP' : ∀ i i' : Fin q, i ≤ i' → P i'.castSucc → P i.castSucc := by
          intro i i' hii hi'
          exact hP i.castSucc i'.castSucc (by simpa using hii) hi'
        obtain ⟨k, hkq, hk⟩ := ih (fun i => P i.castSucc) hP'
        refine ⟨k, Nat.le_succ_of_le hkq, ?_⟩
        intro i
        refine Fin.lastCases ?_ ?_ i
        · have hklt : ¬ q < k := Nat.not_lt.mpr hkq
          simp [hlast, Fin.val_last, hklt]
        · intro j
          simpa [Fin.val_castSucc] using hk j
