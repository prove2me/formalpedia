-- Prove2me | solution 1 for AgnosticTNS.Aux.P533.path_resource_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:14:01.509498+00:00
-- url     : https://prove2.me/submissions/93fe8398-89f0-4593-878d-a02db27c2f63

import Mathlib
import Theorems.hex_df.hex_1b.Thm_AgnosticTNS_Aux_PTH_path_schedule_bounds

open AgnosticTNS AgnosticTNS.Supplement in
theorem solution {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hn : 0 < n) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∃ Ls : LearningSequence n, Ls.L = n ∧ ∀ i : Fin Ls.L,
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        χ ^ cwOrd G π * d ^ (max 1 (Nat.clog d (χ ^ cwOrd G π)) + 1) := by
  obtain ⟨Ls, hL, -, -, hb⟩ := AgnosticTNS.Aux.PTH.path_schedule_bounds d χ hn hχ G π
  refine ⟨Ls, hL, fun i => ?_⟩
  obtain ⟨hr, -, ha⟩ := hb i
  calc rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i
      ≤ χ ^ cwOrd G π * d ^ (1 + max 1 (Nat.clog d (χ ^ cwOrd G π))) :=
        Nat.mul_le_mul hr (Nat.pow_le_pow_right (by omega) ha)
    _ = _ := by rw [add_comm 1]
