-- Prove2me | Theorems.hex_1c.hex_d7.Thm_SharpQCap_lemma_S3
-- name    : SharpQCap.lemma_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:36.418945+00:00
-- url     : https://prove2.me/theorems/1cd7565c-f1fb-52d0-b60e-ae1c96a3a5b5
-- title:
--   Lemma S3 — the weight matrix $W$ from a low-degree NOR approximation
-- statement:
--   Let $C$ be a constant with the property of Theorem S2 (de Wolf: $C\ge1$ and $\mathrm{NOR}_n$ has $\varepsilon$-approximating real multilinear polynomials of degree at most $C(\sqrt n+\sqrt{n\ln(1/\varepsilon)})$ for all $n$ and $\varepsilon\in[2^{-n},1/3]$), and set $a=1/(4C^2)$. For every integer $t$ with $4C\sqrt n\le t\le n/2$ there is a real symmetric matrix $W$ indexed by $\{0,1\}^n$ with
--   $$W\mathbf 1=\mathbf 1,\quad W_{xy}\ne0\Rightarrow s(x,y)\le t,\quad\|W-U\|_\infty\le2\exp(-at^2/n),\quad\max_x\sum_y|W_{xy}|\le\Big(\sum_{j=0}^t\binom nj\Big)^{1/2}.$$
--
--   Differences from the source:
--   - reading: Let C_app be as in Theorem S2 → hypothesis IsNORApproxConst C (Theorem S2's property of C); the lemma for every such C; reason: Theorem S2 is quoted from de Wolf [21] and excluded from the mission; the lemma uses only that property
--   - encoding: integer t → t : ℕ; reason: 4C√n ≤ t forces t ≥ 0
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Lemma S3, p. 13

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Lemma S3, p. 13:
"Let `C_app` be as in Theorem S2 and set `a := 1/(4C_app²)`. For every integer `t` with
`4C_app√n ≤ t ≤ n/2` (S19) there is a real symmetric matrix `W ∈ ℝ^{2ⁿ×2ⁿ}`, indexed by `{0,1}ⁿ`,
satisfying `W1 = 1` (S20), `W_{xy} ≠ 0 ⟹ s(x, y) ≤ t` (S21), `‖W − U‖_∞ ≤ 2 exp(−at²/n)` (S22),
`max_x ∑_y |W_{xy}| ≤ (∑_{j=0}^t C(n, j))^{1/2}` (S23)."

"Let `C_app` be as in Theorem S2" is the hypothesis `IsNORApproxConst C` (Theorem S2 is quoted from
de Wolf [21] and is not part of this mission); the lemma is stated for every such `C`.
-/

open Matrix

namespace SharpQCap

/-- **Lemma S3.** The weight matrix built from a low-degree approximation of `NORₙ`. -/
theorem lemma_S3 (C : ℝ) (hC : IsNORApproxConst C) (n t : ℕ)
    (ht₁ : 4 * C * Real.sqrt n ≤ t) (ht₂ : (t : ℝ) ≤ n / 2) :
    ∃ W : Matrix (Fin n → Bool) (Fin n → Bool) ℝ, W.IsSymm ∧
      W *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
      (∀ x y, W x y ≠ 0 → agree x y ≤ t) ∧
      opNormR (W - Umat n) ≤ 2 * Real.exp (-((1 / (4 * C ^ 2)) * (t : ℝ) ^ 2 / n)) ∧
      ∀ x, ∑ y, |W x y| ≤
        (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 2) := by sorry

end SharpQCap
