-- Prove2me | Theorems.hex_0d.hex_6b.Thm_CityCBC_rf_prefixFree
-- name    : CityCBC.rf_prefixFree
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:50:54.402469+00:00
-- url     : https://prove2.me/theorems/0d6bb055-de4b-59c6-9583-4ec0d5c75994
-- title:
--   CBC-MAC over a random function is a PRF on prefix-free messages
-- statement:
--   A deterministic adaptive distinguisher that makes at most $q$ queries, each a nonempty message of at most $\ell$ blocks, none a prefix of another (against every oracle), distinguishes CBC-MAC $\mathrm{cbc}_\rho$ over a uniform random function $\rho : G \to G$ from a uniform random function on messages with advantage at most $\frac{q\ell\,(q\ell-1)}{2|G|}$.
-- source:
--   Petrank–Rackoff, J. Cryptology 13 (2000), https://doi.org/10.1007/s001450010009; Bellare–Kilian–Rogaway, https://doi.org/10.1006/jcss.1999.1694

import Mathlib
import Definitions.hex_9a.hex_8b.Def_CityCBC

open CityCBC

/-- **CBC-MAC over a random function is a PRF on prefix-free messages.** A distinguisher
making at most `q` queries, each a nonempty message of at most `ℓ` blocks, none a prefix
of another, tells CBC-MAC over a uniform random function `ρ : G → G` from a uniform
random function on messages with advantage at most `qℓ (qℓ - 1) / (2 |G|)`. -/
theorem CityCBC.rf_prefixFree {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q ℓ : ℕ} (D : Dist (Msg G ℓ) G) (hq : D.QueryBounded q)
    (hne : NonemptyQueries D) (hpf : PrefixFree D) :
    adv D (fun ρ : G → G => cbcMac ρ) (fun R : Msg G ℓ → G => R)
      ≤ ((q * ℓ : ℕ) : ℝ) * ((q * ℓ : ℕ) - 1) / (2 * Fintype.card G) := by
  sorry
