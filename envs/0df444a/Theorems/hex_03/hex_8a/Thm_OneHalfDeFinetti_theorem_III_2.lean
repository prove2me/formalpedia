-- Prove2me | Theorems.hex_03.hex_8a.Thm_OneHalfDeFinetti_theorem_III_2
-- name    : OneHalfDeFinetti.theorem_III_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:06.933863+00:00
-- url     : https://prove2.me/theorems/038a8764-d734-5f7a-aa68-80b85751887a
-- title:
--   Theorem III.2: $\|\operatorname{tr}_{n-k}\rho^n_\lambda-f_k(r)\|=\frac12\sum_\mu\dim V_\mu|\frac{s^\star_\mu(\lambda)}{(n\downharpoonright k)}-s_\mu(r)|$
-- statement:
--   For $\lambda\in\mathrm{Par}(n,d)$, $r\in\mathrm{Spec}_d$ and $k\le n$,
--   $$\tfrac12\big\|\operatorname{tr}_{n-k}\rho^n_\lambda-f_k(r)\big\|_1=\frac12\sum_{\mu\in\mathrm{Par}(k,d)}\dim V_\mu\,\Big|\frac{s^\star_\mu(\lambda)}{(n\downharpoonright k)}-s_\mu(r)\Big|,$$
--   with $s_\mu$ the Schur function (16), $s^\star_\mu$ the shifted Schur function (17) over reverse tableaux and $(n\downharpoonright k)=n(n-1)\cdots(n-k+1)$, $(n\downharpoonright0)=1$.
--
--   Differences from the source:
--   - encoding: k ≤ n implicit in tr_{n−k} → explicit hypothesis k ≤ n; reason: tr_{n−k} is only defined for k ≤ n
--   - encoding: Spec_d, the d-dimensional spectra → all probability vectors r ∈ ℝ^d in any order; reason: f_k(r) is invariant under permuting r (p. 11); same set of states
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Theorem III.2, p. 7

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
import Definitions.hex_af.hex_53.Def_OneHalfDeFinetti_Werner

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem III.2** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 7). For `λ ∈ Par(n, d)`, `r ∈ Spec_d` and `k ≤ n`,
`‖tr_{n−k} ρ^n_λ − f_k(r)‖ = ½ ∑_{µ ∈ Par(k,d)} dim V_µ |s⋆_µ(λ)/(n ⇂ k) − s_µ(r)|` (half trace norm on the left;
`(n ⇂ k)` the falling factorial, `= 1` for `k = 0`). -/
theorem theorem_III_2 (d n k : ℕ) (hkn : k ≤ n) (la : Fin d → ℕ) (hla : la ∈ Par n d)
    (r : Fin d → ℝ) (hr : r ∈ Spec d) :
    tdist (marginal k (wernerExtreme d n la)) (twirledProduct d k r) =
      (1 / 2 : ℝ) * ∑ mu ∈ Par k d, (dimV mu : ℝ) *
        |shiftedSchur d mu (fun i => (la i : ℝ)) / (n.descFactorial k : ℝ) - schur d mu r| := by sorry

end OneHalfDeFinetti
