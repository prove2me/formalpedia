-- Prove2me | Theorems.hex_1f.hex_e9.Thm_CityLyu_witness_indist
-- name    : CityLyu.witness_indist
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:41.471806+00:00
-- url     : https://prove2.me/theorems/1fe9b436-dcb8-5fc9-b6f2-84930070d2c5
-- title:
--   Perfect witness indistinguishability, including aborted runs
-- statement:
--   Let $\beta\le B$ and let $S,S^\prime\in\mathbb{Z}^{m\times k}$ both satisfy the masking condition $\|Sc\|_\infty\le\beta$ for every challenge, with $AS=AS^\prime \pmod q$. Then for every view $v=(w,c,o)$, where $o$ is a response $z$ or the abort symbol $\bot$, the probability over $y\gets[-B,B]^m$ and $c\gets\mathrm{chal}$ that an honest run has view $v$ is the same under $S$ and under $S^\prime$. The commitment $w=Ay$ is part of the view even when the prover aborts.
-- source:
--   cf. V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35 — witness indistinguishability of the identification scheme (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- Perfect witness indistinguishability, including aborted runs. If two secrets `S, S'` have the
same public key `A S = A S' (mod q)` and both satisfy the masking condition `‖S c‖∞ ≤ β ≤ B`, then
the full view `(w, c, z or ⊥)` of an honest run (over `y ← [-B,B]^m`, `c ← chal`) has exactly the
same distribution under `S` and under `S'`. The commitment `w = A y` is part of the view even
when the prover aborts. -/
theorem CityLyu.witness_indist {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S S' : Matrix (Fin m) (Fin k) ℤ) (κ B β : ℕ) (hβ : β ≤ B)
    (hS : CityLyu.Masks S κ (β : ℤ)) (hS' : CityLyu.Masks S' κ (β : ℤ))
    (hpk : CityLyu.pk A S = CityLyu.pk A S') (v : CityLyu.View n m k q) :
    CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
        (fun yc => CityLyu.view A S ((B : ℤ) - β) yc.1 yc.2 = v)
      = CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
        (fun yc => CityLyu.view A S' ((B : ℤ) - β) yc.1 yc.2 = v) := by sorry
