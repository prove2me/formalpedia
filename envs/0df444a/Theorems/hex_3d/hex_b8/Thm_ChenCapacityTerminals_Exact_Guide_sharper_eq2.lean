-- Prove2me | Theorems.hex_3d.hex_b8.Thm_ChenCapacityTerminals_Exact_Guide_sharper_eq2
-- name    : ChenCapacityTerminals.Exact.Guide.sharper_eq2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:23.385759+00:00
-- url     : https://prove2.me/theorems/3db83dcc-1bb0-56b1-a95f-0b9e4e5221df
-- title:
--   Sharper (2): $b(X)\le 4d(1+\min\{R,\lfloor\log_2 n\rfloor\})\,t\,f(X)/L$ off the terminals
-- statement:
--   This is the remark after Lemma 2.3 of the paper: "Multiplying Lemma 2.3 by $t$ proves the sharper coefficient $4d(1+\min\{R,\lfloor\log_2 n\rfloor\})$ in place of $C_d$ in (2)."
--
--   Let $G$ be a prepared network on $n$ vertices with root $r$, and let $1\le d\le n$ and $L>0$ with the root lower bound $\lambda_r(G)\ge L$. Let $c$ be a legal construction with parameters $(d,L,b,t)$ and $R$ rounds, and put $\tau=L/(4d)$. Write $T$ for its terminal set (the early probes together with the marked vertices other than $r$ and the dummy root). Then every vertex set $X\subseteq V\setminus(T\cup\{r\})$ satisfies
--
--   $$
--   b(X)\;\le\;\frac{4d\,\bigl(1+\min\{R,\lfloor\log_2 n\rfloor\}\bigr)\,t}{L}\;f(X),
--   $$
--
--   where $b(X)$ is the in-degree mass of $X$ and $f(X)$ its cut value.
--
--   This is inequality (2) with the explicit coefficient $4d(1+\min\{R,\lfloor\log_2 n\rfloor\})$, which is at most the constant $C_d$ of the paper.
--
--   **Formalization Note.** The terminal set is `Construction.terminals G r τ b t`, the mass is `mass b X`, and $f(X)$ is `cut G X`; $L$ is rational and cast to $\mathbb R$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, remark after Lemma 2.3: 'Multiplying Lemma 2.3 by t proves the sharper coefficient 4d(1+min{R, floor(log2 n)}) in place of C_d in (2)'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.Guide

theorem sharper_eq2 (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hG : Prepared G r) (hd : 1 ≤ d) (hdn : d ≤ G.vertices.card) (hL : 0 < L)
    (hc : LegalConstruction G r d L b t c) :
    -- the sharper coefficient 4d (1 + min {R, ⌊log₂ n⌋}) in place of C_d in (2)
    RootLowerBound G r L → ∀ X ⊆ G.vertices \ (c.terminals G r ((L : ℝ) / (4 * d)) b t ∪ {r}),
      (mass b X : ℝ) ≤
        4 * d * (1 + (min c.rounds (Nat.log2 G.vertices.card) : ℕ)) * t * cut G X / L := by sorry

end ChenCapacityTerminals.Exact.Guide
