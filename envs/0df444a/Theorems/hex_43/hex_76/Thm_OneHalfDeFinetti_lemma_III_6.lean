-- Prove2me | Theorems.hex_43.hex_76.Thm_OneHalfDeFinetti_lemma_III_6
-- name    : OneHalfDeFinetti.lemma_III_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:51.571233+00:00
-- url     : https://prove2.me/theorems/4376bab4-f291-501d-a860-80ef82b8f17a
-- title:
--   Lemma III.6: $\operatorname{tr}_{n-k}\rho^n_\lambda=\sum_\mu\dim V_\mu\frac{s^\star_\mu(\lambda)}{(n\downharpoonright k)}\rho^k_\mu$
-- statement:
--   For $\lambda\in\mathrm{Par}(n,d)$ and $k\le n$,
--   $$\operatorname{tr}_{n-k}\rho^n_\lambda=\sum_{\mu\in\mathrm{Par}(k,d)}\alpha^\lambda_\mu\,\rho^k_\mu,\qquad \alpha^\lambda_\mu=\dim V_\mu\,\frac{s^\star_\mu(\lambda)}{(n\downharpoonright k)},$$
--   with $(n\downharpoonright k)=n(n-1)\cdots(n-k+1)$ ($=1$ for $k=0$) and $s^\star_\mu$ summed over reverse tableaux.
--
--   Differences from the source:
--   - encoding: k ≤ n implicit in tr_{n−k} → explicit hypothesis k ≤ n; reason: tr_{n−k} is only defined for k ≤ n
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Lemma III.6, p. 8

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

/-- **Lemma III.6** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 8). For `λ ∈ Par(n, d)` and `k ≤ n`,
`tr_{n−k} ρ^n_λ = ∑_{µ ∈ Par(k,d)} α^λ_µ ρ^k_µ` with `α^λ_µ = dim V_µ · s⋆_µ(λ) / (n ⇂ k)`. -/
theorem lemma_III_6 (d n k : ℕ) (hkn : k ≤ n) (la : Fin d → ℕ) (hla : la ∈ Par n d) :
    marginal k (wernerExtreme d n la) =
      ∑ mu ∈ Par k d, ((((dimV mu : ℝ) * shiftedSchur d mu (fun i => (la i : ℝ)) /
        (n.descFactorial k : ℝ) : ℝ)) : ℂ) • wernerExtreme d k mu := by sorry

end OneHalfDeFinetti
