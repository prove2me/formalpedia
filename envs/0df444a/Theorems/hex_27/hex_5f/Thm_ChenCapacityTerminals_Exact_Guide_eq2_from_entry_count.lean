-- Prove2me | Theorems.hex_27.hex_5f.Thm_ChenCapacityTerminals_Exact_Guide_eq2_from_entry_count
-- name    : ChenCapacityTerminals.Exact.Guide.eq2_from_entry_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:36:37.048292+00:00
-- url     : https://prove2.me/theorems/275f17de-425c-5600-8437-a59e812d1af5
-- title:
--   Section 2.3: multiplying Lemma 2.3 by $t$ gives $b(X)\le 4d(1+K)tf(X)/L\le C_dtf(X)/L$
-- statement:
--   This is the closing computation of Section 2.3 ("Weighted separation and implementation"), which turns the entry count of Lemma 2.3 into inequality (2) of Theorem 2.1.
--
--   Let $X$ be a legal set: it avoids $r$ and the probes. Suppose that:
--
--   - every component of $T[X]$ has mass at most $t$, so $b(X)\le t\,N$, where $N$ is the number of components;
--   - by Lemma 2.3 with $\tau=L/(4d)$, at most $(1+K)f(X)/\tau$ guide edges enter $X$, where $K=\min\{R,\lfloor\log_2n\rfloor\}\le\lfloor\log_2 n\rfloor$, so $N\le(1+K)f(X)/\tau$;
--   - $L>0$, $t\ge0$, $f(X)\ge0$ and $d\ge1$.
--
--   Then
--   $$b(X)\le 4d(1+K)\,\frac{t\,f(X)}{L}\le C_d\,\frac{t\,f(X)}{L},\qquad C_d=4d(3+\lceil\log_2 n\rceil).$$
--
--   In the paper: "Multiplying Lemma 2.3 by $t$ proves the sharper coefficient $4d(1+\min\{R,\lfloor\log_2n\rfloor\})$ in place of $C_d$ in (2)."
--
--   **Formalization Note.** The number of components $N$ of $T[X]$ equals the number of guide edges entering $X$ (Section 2.3). It enters only through the two hypotheses above.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, 'Weighted separation and implementation': 'Multiplying Lemma 2.3 by t proves the sharper coefficient 4d(1 + min{R, ⌊log2 n⌋}) in place of Cd in (2).' Theorem 2.1, Eq. (2), Cd = 4d(3 + ⌈log2 n⌉).

import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

theorem eq2_from_entry_count (n d K : ℕ) (hd : 1 ≤ d) (hK : K ≤ Nat.log 2 n)
    (L t fX bX Ncomp : ℝ) (hL : 0 < L) (ht : 0 ≤ t) (hf : 0 ≤ fX)
    -- every component of T[X] has mass at most t
    (hmass : bX ≤ t * Ncomp)
    -- Lemma 2.3 with τ = L/(4d): at most (1 + K) f(X)/τ guide edges (= components) enter X
    (hcount : Ncomp ≤ (1 + K) * fX / (L / (4 * d))) :
    -- the sharper coefficient 4d(1 + K) ...
    bX ≤ 4 * d * (1 + K) * t * fX / L ∧
    -- ... and the displayed C_d = 4d(3 + ⌈log₂ n⌉) of Eq. (2)
    bX ≤ 4 * d * (3 + Nat.clog 2 n) * t * fX / L := by sorry

end ChenCapacityTerminals.Exact.Guide
