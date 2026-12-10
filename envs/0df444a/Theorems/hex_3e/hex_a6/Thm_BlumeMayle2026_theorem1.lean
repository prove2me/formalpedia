-- Prove2me | Theorems.hex_3e.hex_a6.Thm_BlumeMayle2026_theorem1
-- name    : BlumeMayle2026.theorem1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:27:29.914864+00:00
-- url     : https://prove2.me/theorems/3ea6a9de-406d-5635-b060-00a810b7e1f5
-- title:
--   Theorem 1: jumps at squarefree composites when $8\nmid h$
-- statement:
--   Let $h>0$ with $8\nmid h$, and let $n$ and $n+h$ be squarefree composite. Then (1) holds iff there are $p,a,b$ with $a>b>0$, $p,\,p+a-b,\,p+a+b,\,p+2a$ all prime, $n=p(p+2a)$ and $n+h=(p+a-b)(p+a+b)$. In this case $h=a^2-b^2$ and $h\ge12$.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Theorem 1

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem theorem1 (n h : ℕ) (hh : 0 < h) (h8 : ¬ 8 ∣ h) (hn : Squarefree n) (hnc : IsComposite n)
    (hnh : Squarefree (n + h)) (hnhc : IsComposite (n + h)) :
    (Jump n h ↔ ∃ p a b : ℕ, b < a ∧ 0 < b ∧ p.Prime ∧ (p + a - b).Prime ∧ (p + a + b).Prime ∧
      (p + 2 * a).Prime ∧ n = p * (p + 2 * a) ∧ n + h = (p + a - b) * (p + a + b)) ∧
    (∀ p a b : ℕ, b < a → n = p * (p + 2 * a) → n + h = (p + a - b) * (p + a + b) →
      h = a ^ 2 - b ^ 2) ∧
    (Jump n h → 12 ≤ h) := by sorry

end BlumeMayle2026
