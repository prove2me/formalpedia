-- Prove2me | Theorems.hex_1f.hex_3d.Thm_ExplicitSuperadd_lemma_5
-- name    : ExplicitSuperadd.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:28.152819+00:00
-- url     : https://prove2.me/theorems/1f3db6bb-71ab-5a0f-bd5c-ccb3a5568bc4
-- title:
--   Lemma 5: $\frac1{Q^2}\operatorname{Tr}(T^\varepsilon_w)=1$ if $T^\varepsilon_w=I$, and $\le B_L/Q$ otherwise
-- statement:
--   Let $M\ge2$, $q\ge1$, $Q=2^q$ and $T_i=\mathrm{ADD}_{B\to A}^i\mathrm{ADD}_{A\to B}\mathrm{ADD}_{B\to A}^{-i}$, $i\in[M]$, on $\mathbb C^Q\otimes\mathbb C^Q$. Suppose $L\ge1$ and $B_L=(4M-1)^{4L}+1$. For any $1\le m\le4L$, $w\in[M]^m$ and $\varepsilon\in\{-1,+1\}^m$, the word $T^\varepsilon_w=T^{\varepsilon_1}_{w_1}\cdots T^{\varepsilon_m}_{w_m}$ satisfies
--
--   $$\frac1{Q^2}\operatorname{Tr}(T^\varepsilon_w)\ \begin{cases}=1,&T^\varepsilon_w=I_{Q^2},\\\le\frac{B_L}{Q},&T^\varepsilon_w\ne I_{Q^2}.\end{cases}\qquad(56)$$
--
--   Differences from the source:
--   - encoding: ε ∈ {−1, +1}^m, T_i^{−1} → ε : Fin m → ℤˣ, T_i^{ε_j} as the integer power (matrix inverse for −1); reason: ℤˣ = {−1, +1}
--   - encoding: (1/Q²) Tr(T^ε_w) ≤ B_L/Q → Re((1/Q²) Tr(T^ε_w)) ≤ B_L/Q; reason: T^ε_w is a permutation matrix, so its trace is a natural number
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Lemma 5, p. 8 (PDF 13)

import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix

/-- Lemma 5, arXiv:2609.26743v2, Supplement p. 8 (PDF 13).
Let `M ≥ 2`, `q ≥ 1`, `Q = 2^q`, `L ≥ 1` and `B_L = (4M − 1)^{4L} + 1`. For any `1 ≤ m ≤ 4L`,
`w ∈ [M]^m` and `ε ∈ {−1, +1}^m`, the word `T^ε_w = T_{w_1}^{ε_1} ⋯ T_{w_m}^{ε_m}` satisfies
`(1/Q²) Tr(T^ε_w) = 1` if `T^ε_w = I_{Q²}`, and `(1/Q²) Tr(T^ε_w) ≤ B_L/Q` if `T^ε_w ≠ I_{Q²}` (56). -/
theorem lemma_5 (M q L m : ℕ) (hM : 2 ≤ M) (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * L) (w : Fin m → Fin M) (ε : Fin m → ℤˣ) :
    (wordProd (Q := 2 ^ q) w ε = 1 →
      (wordProd (Q := 2 ^ q) w ε).trace / (((2 ^ q : ℕ) : ℂ) ^ 2) = 1) ∧
    (wordProd (Q := 2 ^ q) w ε ≠ 1 →
      ((wordProd (Q := 2 ^ q) w ε).trace / (((2 ^ q : ℕ) : ℂ) ^ 2)).re ≤
        (BL M L : ℝ) / (2 ^ q : ℕ)) := by sorry

end ExplicitSuperadd
