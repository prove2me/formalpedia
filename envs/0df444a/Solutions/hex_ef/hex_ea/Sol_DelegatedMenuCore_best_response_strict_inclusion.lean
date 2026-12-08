-- Prove2me | solution 1 for DelegatedMenuCore.best_response_strict_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:00:34.50796+00:00
-- url     : https://prove2.me/submissions/26d7ec9e-a805-49ff-84a9-6ab15329edb1

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG
import Theorems.hex_a0.hex_1c.Thm_DelegatedMenuCore_sumFin_lt_of_le_and_strict

open DelegatedMenuCore

theorem solution {n : Nat} (u : Fin n → Int) (hpos : ∀ i, 0 < u i)
    (S T : Fin n → Bool)
    (hsub : ∀ i, S i = true → T i = true)
    (k : Fin n) (hSk : S k = false) (hTk : T k = true) :
    setUtil u S < setUtil u T := by
  unfold setUtil
  have hle : ∀ i : Fin n, (if S i = true then u i else 0) ≤ (if T i = true then u i else 0) := by
    intro i
    cases hs : S i
    · cases ht : T i
      · simp
      · simp; have := hpos i; omega
    · have ht := hsub i hs; simp [ht]
  have hlt : (if S k = true then u k else 0) < (if T k = true then u k else 0) := by
    simp [hSk, hTk]; exact hpos k
  exact sumFin_lt_of_le_and_strict _ _ hle k hlt
