-- Prove2me | Theorems.hex_19.hex_81.Thm_JoyOfCryptography_claim10_3_guess
-- name    : JoyOfCryptography.claim10_3_guess
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:54:41.607351+00:00
-- url     : https://prove2.me/theorems/1981eed9-58d8-5a3f-93e7-5fb3715784ec
-- title:
--   Claim 10.3 — Guessing libraries over a uniform table
-- statement:
--   Let $D$ be a finite message type with decidable equality and $R$ a finite tag type with decidable equality and $|R|>0$. Let $A$ be an oracle adversary with finite coins whose queries are tagging/reveal queries on $D$ and guess/checktag queries on $D \times R$, and whose reply type is the disjoint sum of tags and Booleans. Let $q \in \mathbb{N}$ and assume `GuessBounded A q`: on every coin value and every branch of the adversary's finite oracle computation tree, at most $q$ guess/verification (`.inr`) queries occur. Then the guessing advantage `advGuess A` — the absolute difference between the probabilities that $A$ outputs `true` against the left guessing library and against the right guessing library, over a uniformly random function $U : D \to R$ and uniform adversary coins — is at most $q / |R|$.
-- source:
--   Mike Rosulek, The Joy of Cryptography, 3 January 2021 draft, chapter 10, section 10.2, Definitions 10.1-10.2, Claim 10.3 and Claim 10.4; https://joyofcryptography.com/pdf/chap10.pdf (consulted copy SHA-256 834479d32b400bdd0f4e835f0b1dc025e7aa1f46f9e7f9549473944a57d5177a) — Claim 10.3 (guessing lemma), section 10.2.

import Mathlib
import Definitions.hex_c2.hex_d7.Def_JoyOfCryptography

namespace JoyOfCryptography

open CityEtM CitySE

/-- Rosulek Claim 10.3 (guessing lemma): `q` guess queries distinguish the left and right
guess/reveal libraries with advantage at most `q / |R|`, over a nonempty finite tag space. -/
theorem claim10_3_guess {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (hR : 0 < Fintype.card R) (A : OAdv (Query D R) (Reply R) Bool) (q : ℕ)
    (hA : GuessBounded A q) :
    advGuess A ≤ (q : ℝ) / (Fintype.card R : ℝ) := by sorry

end JoyOfCryptography
