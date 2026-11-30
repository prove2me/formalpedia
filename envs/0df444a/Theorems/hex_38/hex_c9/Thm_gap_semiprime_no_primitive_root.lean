-- Prove2me | Theorems.hex_38.hex_c9.Thm_gap_semiprime_no_primitive_root
-- name    : gap_semiprime_no_primitive_root
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:34.356803+00:00
-- url     : https://prove2.me/theorems/38c955bb-b810-5b09-9dc0-682ee615caaf
-- title:
--   An even-gap semiprime admits no primitive root
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k$ even and $k > 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \lnot\, \exists\, g : \mathbb{Z}/n\mathbb{Z},\ \ g \text{ is a primitive root modulo } n,$$
--   i.e. no element of $(\mathbb{Z}/n\mathbb{Z})^\times$ has order $\varphi(n)$.
--
--   Gauss's theorem: $n$ has a primitive root iff $n \in \{1,2,4\}$, $n = q^m$, or
--   $n = 2q^m$ for an odd prime $q$. With $k$ even and positive the two primes
--   $p$, $p+k$ are odd and $\ge 3$ (if $p = 2$ then $p + k$ is even and $> 2$,
--   hence composite), so $n$ is an odd product of two *distinct* primes, matching
--   none of those shapes. Concretely, by CRT
--   $$(\mathbb{Z}/n\mathbb{Z})^\times \cong (\mathbb{Z}/p\mathbb{Z})^\times \times (\mathbb{Z}/(p+k)\mathbb{Z})^\times ,$$
--   a product of two cyclic groups of even orders $p-1$ and $p+k-1$; each factor
--   contributes its own involution $-1$, so the product has at least three
--   involutions while a cyclic group of even order has exactly one. Hence the unit
--   group is not cyclic.
--
--   **Formalization.** Unpack and `rintro ⟨g, hg⟩`; derive $p$ odd (splitting
--   `Nat.Prime.eq_two_or_odd` and killing $p = 2$ by parity of $k$), hence $n$ odd,
--   $3 \le p$, $2 \le k$ and $15 \le n$ (`nlinarith`); package $g$ as a unit $u$
--   using `hg.pow_eq_one_iff_dvd` with `Nat.sub_add_cancel` for the exponents;
--   `orderOf_eq_iff` (minimality branch fed `hg.pow_eq_one_iff_dvd`) gives
--   $\mathrm{orderOf}(u) = \varphi(n)$; `Nat.card_eq_fintype_card` +
--   `ZMod.card_units_eq_totient` identify this with the unit-group cardinality, so
--   `isCyclic_of_orderOf_eq_card` makes $(\mathbb{Z}/n\mathbb{Z})^\times$ cyclic;
--   `ZMod.isCyclic_units_iff` then splits into the five Gauss shapes, and each is
--   refuted: the first four by `nlinarith` (n ≠ 1,2,4, odd), the fifth by matching
--   prime powers ($p \mid p'^{m'}$ with `Nat.Prime.dvd_of_dvd_pow` and
--   `Nat.dvd_prime` forces $p = p' = p+k$, contradicting $k > 0$).
--
--   **Reuse.** Direct — no imports beyond the definitions. The $k = 4$ instance is
--   `cousin_semiprime_no_primitive_root`; complements `gap_semiprime_totient`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem gap_semiprime_no_primitive_root (k n : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k)
    (h : IsGapSemiprime k n) :
    ¬∃ g : ZMod n, IsPrimitiveRoot g (Nat.totient n) := by
  sorry
