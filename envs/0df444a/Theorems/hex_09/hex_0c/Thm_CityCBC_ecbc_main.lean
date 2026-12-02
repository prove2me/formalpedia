-- Prove2me | Theorems.hex_09.hex_0c.Thm_CityCBC_ecbc_main
-- name    : CityCBC.ecbc_main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:50:55.227649+00:00
-- url     : https://prove2.me/theorems/090c6164-8640-5dda-8b67-cfe48abaa3ba
-- title:
--   ECBC with a PRF is a PRF on all messages
-- statement:
--   There is a black-box subroutine $\mathrm{impl}$, fixed before the block function, answering one message query with at most $\ell+1$ queries to two independent keys of $F$ (the family $\mathrm{twoKey}\,F$, whose ideal counterpart is a pair of independent random functions), such that for every distinguisher $D$ with at most $q$ queries, $D^{\mathrm{impl}}$ makes at most $q(\ell+1)$ queries, and if $D$ never repeats a query then for every keyed family $F$ with $K$ nonempty, $$\mathrm{Adv}(D;\ \mathrm{ECBC}_{F_{k_1},F_{k_2}},\ \text{random function}) \le \mathrm{Adv}^{\mathrm{prf}}_{\mathrm{twoKey}\,F}(D^{\mathrm{impl}}) + \frac{q(\ell+1)\,(q(\ell+1)-1)}{2|G|}.$$
-- source:
--   Black–Rogaway, J. Cryptology 18(2) 2005, https://doi.org/10.1007/s00145-004-0016-3

import Mathlib
import Definitions.hex_9a.hex_8b.Def_CityCBC

open CityCBC

/-- **ECBC with a PRF is a PRF on all messages.** There is a black-box reduction, fixed
before the block function: a subroutine `impl` that answers one message query with at
most `ℓ + 1` queries to two independent keys of `F` (the family `twoKey F`). For every
distinguisher `D` with at most `q` queries, `D.simulate impl` makes at most `q(ℓ+1)`
queries, and if `D` never repeats a query then for every keyed family `F : K → G → G`,
`Adv(D; ECBC_{F k₁, F k₂}, random function) ≤ Adv^prf_{twoKey F}(D.simulate impl)
  + q(ℓ+1) (q(ℓ+1) - 1) / (2 |G|)`. -/
theorem CityCBC.ecbc_main {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (q ℓ : ℕ) :
    ∃ impl : Msg G ℓ → OComp (Bool × G) G G, (∀ x, (impl x).QueryBounded (ℓ + 1)) ∧
      ∀ D : Dist (Msg G ℓ) G, D.QueryBounded q →
        (D.simulate impl).QueryBounded (q * (ℓ + 1)) ∧
        (NoRepeat D →
          ∀ (K : Type) [Fintype K] [Nonempty K] (F : K → G → G),
            adv D (fun k : K × K => ecbc (F k.1) (F k.2)) (fun R : Msg G ℓ → G => R)
              ≤ prfAdv (twoKey F) (D.simulate impl)
                + ((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G)) := by
  sorry
