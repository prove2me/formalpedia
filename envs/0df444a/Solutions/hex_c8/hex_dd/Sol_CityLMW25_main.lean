-- Prove2me | solution 1 for CityLMW25.main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:02:37.80409+00:00
-- url     : https://prove2.me/submissions/838d934a-af79-4c36-b6ea-4e56a6e170dc

import Mathlib
import Definitions.hex_cd.hex_fe.Def_CityLMW25
import Theorems.hex_6c.hex_8b.Thm_CityLMW25_srf_of_crypto
import Theorems.hex_4b.hex_0c.Thm_CityLMW25_no_srf

namespace CityLMW25

theorem main' {N M ℓ : ℕ} {X Y D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) {tB tK tP tQ Bq : ℕ}
    (hB : ∀ x, (B x).QB tB) (hq : S.QBounds tK tP tQ)
    (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct B (1 / 20)) (hs : S.Secure B Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * (Real.logb 2 (Fintype.card S.K) +
      ((tB * tK : ℕ) + 40 * N * ((tB * tQ : ℕ) : ℝ) ^ 2 * (tB * tP : ℕ)) *
        Real.logb 2 (2 * Fintype.card D + 1)) := by
  obtain ⟨T, hTq, hTK, hTc, hTs⟩ := srf_of_crypto S B hB hq
  have := no_srf T hTq hN hℓ (hTc _ hc) (hTs _ _ hs)
  rw [hTK] at this
  exact this


end CityLMW25

open CityLMW25 in
theorem solution {N M ℓ : ℕ} {X Y D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) {tB tK tP tQ Bq : ℕ}
    (hB : ∀ x, (B x).QB tB) (hq : S.QBounds tK tP tQ)
    (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct B (1 / 20)) (hs : S.Secure B Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * (Real.logb 2 (Fintype.card S.K) +
      ((tB * tK : ℕ) + 40 * N * ((tB * tQ : ℕ) : ℝ) ^ 2 * (tB * tP : ℕ)) *
        Real.logb 2 (2 * Fintype.card D + 1)) := by
  apply CityLMW25.main' <;> assumption
