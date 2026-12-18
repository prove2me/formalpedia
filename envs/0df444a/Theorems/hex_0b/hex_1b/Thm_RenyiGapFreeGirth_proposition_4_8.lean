-- Prove2me | Theorems.hex_0b.hex_1b.Thm_RenyiGapFreeGirth_proposition_4_8
-- name    : RenyiGapFreeGirth.proposition_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:34.580837+00:00
-- url     : https://prove2.me/theorems/0b1b9e6b-6e4f-512d-a167-fbd90b8caa09
-- title:
--   Proposition 4.8 (A von Neumann certificate) for $r=1$
-- statement:
--   Let $k\ge1$, $\gamma\ge2$, $r=1$, so $G=F_k^\gamma$, $K=2\gamma k$, $D=K$. Let $\pi:G\to O(n)$ be a real orthogonal representation satisfying (62) and $F\in M_n(\mathbb R)$ with $F=F^T$, $0\preceq F\preceq I_n$. Suppose $C\ge0$ and $0<\delta<K^{-2}$ satisfy $\|FT_AF\|\le C\|A\|_{HS}$ for every $A\in\mathcal A_K$ and $(K+1)\tau_n(I_n-F^2)\le\delta$ (88). With $\varepsilon=K^2\delta$,
--   $$\Delta_1(\Phi_F;\Omega_n)\ge\frac{\gamma-1}\gamma\log2+\frac{\log K}K-2\log\Big(1+\frac{C^2}K\Big)-2\varepsilon\log K-h_b(\varepsilon).\qquad(89)$$
--
--   Differences from the source:
--   - encoding: H_min,p(Φ) as a minimum over D(C^n) → infimum (sInf) of the output-entropy set over all states; reason: the set is nonempty and bounded below by 0, so its infimum is the minimum the paper says is attained
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 4.8, p. 21

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 4.8 (A von Neumann certificate)**, arXiv:2610.06533v1, p. 21.
Let `k ≥ 1`, `γ ≥ 2`, `r = 1` (`G = F_k^γ`, `K = 2γk`, `D = K`). Let `π : G → O(n)` be a real
orthogonal representation satisfying (62) and `F ∈ M_n(ℝ)` with `F = Fᵀ`, `0 ⪯ F ⪯ Iₙ`. Suppose
`C ≥ 0` and `0 < δ < K^{−2}` satisfy `‖F T_A F‖ ≤ C‖A‖_HS` for every `A ∈ A_K` and
`(K + 1)τₙ(Iₙ − F²) ≤ δ` (88). With `ε = K²δ`,
`Δ₁(Φ_F; Ωₙ) ≥ ((γ − 1)/γ) log 2 + (log K)/K − 2 log(1 + C²/K) − 2ε log K − h_b(ε)` (89). -/
theorem proposition_4_8 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k γ : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ)
    (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ)))
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ0 : 0 < δ) (hδK : δ < 1 / (Kof k γ : ℝ) ^ 2)
    (h88a : CompressT (brOf π) F C)
    (h88b : ((Kof k γ : ℝ) + 1) * ntr (1 - F * F) ≤ δ) :
    let K : ℝ := Kof k γ
    let ε : ℝ := K ^ 2 * δ
    ((γ : ℝ) - 1) / γ * Real.log 2 + Real.log K / K - 2 * Real.log (1 + C ^ 2 / K)
        - 2 * ε * Real.log K - hb ε ≤ gap (chanForm (brOf π) F) ((1 : ℝ) : WithTop ℝ) := by sorry

end RenyiGapFreeGirth
