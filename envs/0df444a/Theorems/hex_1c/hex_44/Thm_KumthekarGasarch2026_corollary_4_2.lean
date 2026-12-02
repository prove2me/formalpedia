-- Prove2me | Theorems.hex_1c.hex_44.Thm_KumthekarGasarch2026_corollary_4_2
-- name    : KumthekarGasarch2026.corollary_4_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:02:36.379571+00:00
-- url     : https://prove2.me/theorems/1c4454b7-723c-5835-815b-2a2b0704bc4d
-- title:
--   Corollary 4.2: one gap inequality gives the exact formula
-- statement:
--   Here $P:\mathbb N\to\mathbb N$ is strictly increasing with $P(1)=1$, and $h\ge2$ is such that $P(1),\dots,P(h-1)$ are odd and $P(h)$ is even, with strictly increasing gaps, $a\ge h$, and $P(a+1)-P(a)\ge P(h)-2$. Then $R_2(x-y=aP(z))=aP(a+1)+W(aP(z),2)$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 10, Corollary 4.2

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem corollary_4_2 {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1)
    (hgap : ∀ n, 1 ≤ n → P (n + 1) + P (n + 1) < P (n + 2) + P n) {h : ℕ} (h2 : 2 ≤ h)
    (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (hga : P a + P h ≤ P (a + 1) + 2) :
    rado2 a P = a * P (a + 1) + vdW2 (fun z => a * P z) := by sorry
end KumthekarGasarch2026
