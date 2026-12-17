-- Prove2me | Theorems.hex_3d.hex_c8.Thm_JoyOfCryptography_claim10_4_prf_mac
-- name    : JoyOfCryptography.claim10_4_prf_mac
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:55:42.748563+00:00
-- url     : https://prove2.me/theorems/3dc89986-fab6-528f-8673-94139c7e05d6
-- title:
--   Claim 10.4 — A PRF is a MAC under adaptive verification
-- statement:
--   Let $D$ be a finite message type and $R$ a finite tag type, both with decidable equality, with $|R|>0$. Let $F$ be a PRF family $D \to R$ in the sense of `CitySE.PRF`, and let $A$ be an oracle adversary with finite coins against the MAC query/reply interface, making at most $q$ verification/guess queries on every coin value and every branch (`GuessBounded A q`). Let $\mathrm{prfMac}(F)$ be the deterministic MAC whose tag is $F_k(m)$ and whose verification recomputes the tag. Then the adaptive-verification MAC advantage `advMAC (prfMac F) A` (the absolute difference between the real and fake MAC library probabilities) is at most
--   $$\mathrm{advPRF}\,F\,(\mathrm{macPRFRedReal}\,A) + \mathrm{advPRF}\,F\,(\mathrm{macPRFRedFake}\,A) + \frac{q}{|R|},$$
--   where `macPRFRedReal A` is the fixed PRF distinguisher that simulates the real MAC library through one PRF oracle and `macPRFRedFake A` is the fixed PRF distinguisher that simulates the fake MAC library by querying the PRF for `gettag` and answering `checktag` from recorded pairs.
-- source:
--   Mike Rosulek, The Joy of Cryptography, 3 January 2021 draft, chapter 10, section 10.2, Definitions 10.1-10.2, Claim 10.3 and Claim 10.4; https://joyofcryptography.com/pdf/chap10.pdf (consulted copy SHA-256 834479d32b400bdd0f4e835f0b1dc025e7aa1f46f9e7f9549473944a57d5177a) — Claim 10.4 (PRF is a MAC), section 10.2.

import Mathlib
import Definitions.hex_c2.hex_d7.Def_JoyOfCryptography

namespace JoyOfCryptography

open CityEtM CitySE

/-- Rosulek Claim 10.4 (a PRF is a MAC): `prfMac F` has adaptive-verification MAC
advantage bounded by the two fixed PRF reductions plus the Claim 10.3 guessing term. -/
theorem claim10_4_prf_mac {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (hR : 0 < Fintype.card R) (F : PRF D R)
    (A : OAdv (Query D R) (Reply R) Bool) (q : ℕ) (hA : GuessBounded A q) :
    advMAC (prfMac F) A ≤
      advPRF F (macPRFRedReal A) + advPRF F (macPRFRedFake A) +
        (q : ℝ) / (Fintype.card R : ℝ) := by sorry

end JoyOfCryptography
