-- Prove2me | Theorems.hex_1b.hex_bd.Thm_KumthekarGasarch2026_lemma_2_3
-- name    : KumthekarGasarch2026.lemma_2_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:01:27.864902+00:00
-- url     : https://prove2.me/theorems/1bbd8066-0c68-532a-806e-12b4073458d6
-- title:
--   Lemma 2.3: W(aP(z),2) = aP(h)+1
-- statement:
--   Here $P:\mathbb N\to\mathbb N$ is strictly increasing with $P(1)=1$, and $h\ge2$ is such that $P(1),\dots,P(h-1)$ are odd and $P(h)$ is even, and $a\ge1$. Then $W(aP(z),2)=aP(h)+1$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 3, Lemma 2.3

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem lemma_2_3 {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) (ha : 1 ≤ a) {h : ℕ}
    (h2 : 2 ≤ h) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0) :
    vdW2 (fun z => a * P z) = a * P h + 1 := by sorry
end KumthekarGasarch2026
