-- Prove2me | Theorems.hex_23.hex_b3.Thm_RGGThreshold_rbg_ab
-- name    : RGGThreshold.rbg_ab
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:16.326948+00:00
-- url     : https://prove2.me/theorems/23b3063f-ea1d-49f2-9acc-1fe7202a717b
-- title:
--   An elementary inequality for the row sums of $Mm$ in Lemma 7.4
-- statement:
--   Let $Q\ge 1$, $K\ge 0$, $p>0$, $n\ge 1$, $L\ge 1$, $d>0$, $E_1\ge 0$, and put $r=10\sqrt{nL}/\sqrt d$. Assume
--   $$2Qr\le 1,\qquad \sqrt d\,E_1 n\le \tfrac16,\qquad 24\cdot 300Q^4(K+2)r\sqrt n\le 1,\qquad (180Qpn)^2\le d,\qquad p\sqrt n\ge 1 .$$
--   Then, with $\gamma=300Q^4(K+2)r$,
--   $$\tfrac32Q^2(K+2)p\sqrt{nL}+\frac{\sqrt d}{2}\Big(2Q\frac{r}{\sqrt d}\,3Q^2Kp^2n+2QKpn\,E_1+\gamma\big(2QKpn(\tfrac1{\sqrt d}+2Q\tfrac{r}{\sqrt d})+nE_1\big)\Big)\le 2Q^2(K+2)\,p\sqrt{nL}.$$
--   This is the arithmetic step that turns the termwise estimate of $\sum_j M_{ij}m_j$ (main part plus Taylor, moment-approximation and correction errors) into the clean bound $|(Mm)_i|\le 2Q^2(K+2)p\sqrt{nL}$ used in the proof of Lemma 7.4.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Section 8.3, bound on $\|Mm\|_\infty$ (p.30), explicit-constant arithmetic step

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbg_ab (Q K p n L d r E1 : ℝ) (hQ1 : 1 ≤ Q) (hK : 0 ≤ K) (hp0 : 0 < p) (hn1 : 1 ≤ n)
    (hL1 : 1 ≤ L) (hd0 : 0 < d) (hr : r = 10 * Real.sqrt (n * L) / Real.sqrt d)
    (hrr : 2 * Q * r ≤ 1) (hE1 : Real.sqrt d * E1 * n ≤ 1 / 6) (hE10 : 0 ≤ E1)
    (hg : 24 * (300 * Q ^ 4 * (K + 2) * r) * Real.sqrt n ≤ 1)
    (F2 : (180 * Q * p * n) ^ 2 ≤ d) (hpsn : 1 ≤ p * Real.sqrt n) :
    3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * L)) +
      Real.sqrt d / 2 * (2 * Q * (r / Real.sqrt d) * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1 * (2 * Q * (K * p * n)) +
        300 * Q ^ 4 * (K + 2) * r *
          (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * (r / Real.sqrt d)) + n * E1)) ≤
      2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * L)) := by sorry

end RGGThreshold
