-- Prove2me | Theorems.hex_36.hex_52.Thm_RenyiGapFreeGirth_proposition_6_3
-- name    : RenyiGapFreeGirth.proposition_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:44.901784+00:00
-- url     : https://prove2.me/theorems/3652974c-a14b-5697-ad97-9bdcc82844b5
-- title:
--   Proposition 6.3 (Uniform compression and algebraicity) of the filter $F=(I_n+R)^{-1/2}$
-- statement:
--   For the branch matrices (104) and parameters (108) (any $p_0>0$, integer $r\ge1$): the matrix $R=R_2+R_\infty$ is real symmetric and positive semidefinite; the filter $F=(I_n+R)^{-1/2}$ has real algebraic entries and satisfies $F=F^T$, $0\prec F\preceq I_n$; for every $A\in\mathcal A_D$ and $z\in\mathbb C^D$, $\|FT_AF\|\le C_r\|A\|_{HS}$ and $FL_z^*L_zF\preceq B_r\|z\|_2^2I_n$ (125); consequently (2) defines a channel $\Phi_F$ with real algebraic entries.
--
--   Differences from the source:
--   - encoding: σ_d through the basis (114) of A_D → uniform measure on the unit sphere of ℝ^{ordered pairs s≠t}, mapped by A_st = ((x_st+x_ts)+i(x_st−x_ts))/2; reason: another orthonormal basis of A_D; the uniform measure on the HS sphere does not depend on the basis
--   - encoding: F real symmetric, computed by (124) → F computed as a complex matrix; the channel uses F.map Complex.re; reason: the item asserts that F has zero imaginary part, so both agree
--   - encoding: channel = completely positive trace-preserving linear map → IsLinearMap, positive semidefinite Choi matrix, trace preserving; reason: Choi criterion for complete positivity in finite dimensions
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
--   - encoding: a channel "with real algebraic entries" → HasRealAlgEntries: every Choi coefficient [Φ(E_ij)]_st has zero imaginary part and real part algebraic over ℚ; reason: these coefficients are the entries of the channel in the fixed matrix-unit bases
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 6.3, p. 32

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 6.3 (Uniform compression and algebraicity)**, arXiv:2610.06533v1, p. 32.
For the branch matrices (104) and parameters (108) (any `p₀ > 0`, `r ≥ 1`): `R = R₂ + R_∞` is real
symmetric and positive semidefinite; the filter `F = (Iₙ + R)^{−1/2}` has real algebraic entries and
satisfies `F = Fᵀ`, `0 ≺ F ⪯ Iₙ`; for every `A ∈ A_D` and `z ∈ ℂ^D`, `‖F T_A F‖ ≤ C_r‖A‖_HS` and
`F L_z^*L_z F ⪯ B_r‖z‖₂² Iₙ` (125); consequently (2) defines a channel `Φ_F` with real algebraic
entries. -/
theorem proposition_6_3 (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (∀ i j, (Rmain p0 r i j).im = 0) ∧ (Rmain p0 r).IsHermitian ∧ (Rmain p0 r).PosSemidef ∧
    (∀ i j, IsRealAlg (Fmain p0 r i j)) ∧ (Fmain p0 r)ᵀ = Fmain p0 r ∧
    (Fmain p0 r).PosDef ∧ (1 - Fmain p0 r).PosSemidef ∧
    Compress (Wpar p0 r) ((Fmain p0 r).map Complex.re) (Cr r) (Brr r) ∧
    IsChannel (PhiMain p0 r) ∧ HasRealAlgEntries (PhiMain p0 r) := by sorry

end RenyiGapFreeGirth
