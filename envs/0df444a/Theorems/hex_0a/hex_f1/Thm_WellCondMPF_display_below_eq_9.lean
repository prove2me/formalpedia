-- Prove2me | Theorems.hex_0a.hex_f1.Thm_WellCondMPF_display_below_eq_9
-- name    : WellCondMPF.display_below_eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:48.346966+00:00
-- url     : https://prove2.me/theorems/0af1a6b9-0ee2-592e-81fe-16a911582078
-- title:
--   Display below Eq. (9): $|a'_j|\le|a''^{(2m)}_j|$ (corrected: $a'_j$ outside the product)
-- statement:
--   Let $m\ge1$ and $x_q=x_q^{(2m)}=\sin^2(\pi(2q-1)/(8m))$, $q\in[2m]$. Let $a'_j$ be the Eq. (5) coefficients of the first $m$ points, $k'_q=1/\sqrt{x_q}$, $q\in[m]$, and $a''^{(2m)}_j$ those of all $2m$ Chebyshev exponents of order $4m$. Then for every $j\in[m]$
--
--   $$|a'_j|\le\Big|a'_j\prod_{q=m+1}^{2m}\frac{1}{1-x_j/x_q}\Big|=|a''^{(2m)}_j|,$$
--
--   because $x_q$ increases in $q$, so each factor exceeds $1$.
--
--   Differences from the source:
--   - correction: |a′_j| ≤ |Π_{q=m+1}^{2m} a′_j/(1 − x_j/x_q)| = |a″_j^{(2m)}| (a′_j printed inside the product, so it appears m times) → |a′_j| ≤ |a′_j · Π_{q=m+1}^{2m} 1/(1 − x_j/x_q)| = |a″_j^{(2m)}|; reason: the paper derives the display 'from Eq. (5)', whose product over [2m]∖{j} factors as a′_j times the product over q = m+1..2m; the literal reading is false: at m = 2, j = 2, a′_2 = −0.1407, a″_2^{(4)} = −0.3742, the literal product is 0.0526, so both the inequality and the equality fail
--   - encoding: one-based j ∈ [m], q ∈ {m+1, …, 2m} → j : Fin m standing for the paper's j + 1; q ranges over Finset.Icc (m+1) (2m) with one-based chebX; a″^{(2m)} indexed by Fin (2m) through Fin.castLE; reason: same indices
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, display below Eq. (9), p. 3

import Mathlib
import Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct
import Definitions.hex_25.hex_eb.Def_WellCondMPF_Chebyshev

set_option autoImplicit false

namespace WellCondMPF

/-- **Display below Eq. (9)** (arXiv:1907.11679v2, p. 3; corrected: the factor `a′_j` stands
outside the product). For `m ≥ 1` take the first `m` of the `2m` Chebyshev points
`x_q = x_q^{(2m)}` as nodes, `k′_q = 1/√x_q`, and let `a′_j` be their Eq. (5) coefficients. Then
for every `j ∈ [m]`
`|a′_j| ≤ |a′_j Π_{q=m+1}^{2m} 1/(1 − x_j/x_q)| = |a″_j^{(2m)}|`,
where `a″^{(2m)}` are the Eq. (5) coefficients of all `2m` Chebyshev exponents of order `4m`.
The index `j : Fin m` is the paper's `j + 1`; `q` runs over the paper's indices `m+1, …, 2m`. -/
theorem display_below_eq_9 (m : ℕ) (hm : 1 ≤ m) (j : Fin m) :
    |eq5Coef (halfK m) j| ≤
        |eq5Coef (halfK m) j *
          ∏ q ∈ Finset.Icc (m + 1) (2 * m),
            1 / (1 - chebX (2 * m) ((j : ℕ) + 1) / chebX (2 * m) q)| ∧
      |eq5Coef (halfK m) j *
          ∏ q ∈ Finset.Icc (m + 1) (2 * m),
            1 / (1 - chebX (2 * m) ((j : ℕ) + 1) / chebX (2 * m) q)| =
        |eq5Coef (chebK (2 * m)) (Fin.castLE (by omega) j)| := by sorry

end WellCondMPF
