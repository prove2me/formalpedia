-- Prove2me | Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
-- name    : FrictionAuction.active_requirement_after_perturbation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:24:47.36177+00:00
-- url     : https://prove2.me/theorems/0afc1b9a-955b-5bf8-a462-421dcc69f68b
-- title:
--   Demand attains the old requirement on the active goods
-- statement:
--   Let $p$ be a nonnegative price vector, $d$ a nonnegative direction and $X$ the positive support of $d$. For all sufficiently small positive step lengths, every bundle $x$ demanded by buyer $i$ at the new prices satisfies
--   $$x\in D_i(p),\qquad x(X)=\mu_i(X;p).$$
--
--   This identifies the face of the initial demand set on which demand can persist as prices begin to rise on $X$.
-- source:
--   Oki and Sato, arXiv:2604.10563v3, Proposition 3.8(i), p. 11, https://arxiv.org/pdf/2604.10563v3

import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
open FrictionAuction Finset

theorem FrictionAuction.active_requirement_after_perturbation {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ i : N, ∀ x ∈ demand mk i (p + e • d),
        x ∈ demand mk i p ∧ setSum x (posSupp d) = req mk i (posSupp d) p := by sorry
