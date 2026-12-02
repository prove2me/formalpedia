-- Prove2me | Theorems.hex_1d.hex_e7.Thm_KumthekarGasarch2026_lemma_3_2
-- name    : KumthekarGasarch2026.lemma_3_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:01:39.930119+00:00
-- url     : https://prove2.me/theorems/1de7aa9d-f536-5a23-bf05-71c36359f586
-- title:
--   Lemma 3.2: upper bound for R_2
-- statement:
--   Here $P:\mathbb N\to\mathbb N$ is strictly increasing with $P(1)=1$, and $h\ge2$ is such that $P(1),\dots,P(h-1)$ are odd and $P(h)$ is even, and $a\ge h$. Then every 2-colouring of $[1,aP(a+1)+aP(h)+1]$ has a monochromatic solution of $x-y=aP(z)$; hence $R_2(x-y=aP(z))\le aP(a+1)+aP(h)+1$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 4, Lemma 3.2

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem lemma_3_2 {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ}
    (h2 : 2 ≤ h) (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0) (f : ℕ → Bool) :
    HasMonoSol a P (a * P (a + 1) + a * P h + 1) f := by sorry
end KumthekarGasarch2026
