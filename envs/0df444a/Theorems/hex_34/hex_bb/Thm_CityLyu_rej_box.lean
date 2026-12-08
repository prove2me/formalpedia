-- Prove2me | Theorems.hex_34.hex_bb.Thm_CityLyu_rej_box
-- name    : CityLyu.rej_box
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:41.194598+00:00
-- url     : https://prove2.me/theorems/34bbf785-85e5-5ae1-ba4a-099f2d5c9deb
-- title:
--   Rejection sampling on the integer box $[-B,B]^m$
-- statement:
--   Let $\beta\le B$, $v\in\mathbb{Z}^m$ with $\|v\|_\infty\le\beta$, and $y$ uniform on $[-B,B]^m$. Then (1) $\Pr[y+v=t]=(2B+1)^{-m}$ for every $t\in[-(B-\beta),B-\beta]^m$; (2) $\Pr[\|y+v\|_\infty\le B-\beta]=\rho^m$ with $\rho=\frac{2(B-\beta)+1}{2B+1}$; (3) $\rho^m\ge 1-\frac{2m\beta}{2B+1}$.
-- source:
--   cf. V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35 — the rejection step in $m$ coordinates; the acceptance estimate is given here as a Bernoulli lower bound (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- `m`-dimensional rejection sampling. Let `‖v‖∞ ≤ β ≤ B` and let `y` be uniform on `[-B, B]^m`.
Then (1) every `t` in the small box `[-(B-β), B-β]^m` is hit by `y + v` with probability exactly
`(2B+1)^{-m}`, (2) `y + v` lands in the small box with probability exactly
`((2(B-β)+1)/(2B+1))^m`, and (3) this acceptance probability is at least `1 - 2mβ/(2B+1)`. -/
theorem CityLyu.rej_box (m B β : ℕ) (hβ : β ≤ B) (v : Fin m → ℤ)
    (hv : CityLyu.InBox (β : ℤ) v) :
    (∀ t ∈ CityLyu.box m ((B : ℤ) - β),
        CityLyu.prob (CityLyu.box m B) (fun y => y + v = t) = 1 / (2 * (B : ℚ) + 1) ^ m) ∧
      CityLyu.prob (CityLyu.box m B) (fun y => CityLyu.InBox ((B : ℤ) - β) (y + v))
        = CityLyu.accRate B β ^ m ∧
      1 - 2 * (m : ℚ) * β / (2 * (B : ℚ) + 1) ≤ CityLyu.accRate B β ^ m := by sorry
