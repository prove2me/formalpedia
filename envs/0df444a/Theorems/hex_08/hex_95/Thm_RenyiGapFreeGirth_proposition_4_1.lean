-- Prove2me | Theorems.hex_08.hex_95.Thm_RenyiGapFreeGirth_proposition_4_1
-- name    : RenyiGapFreeGirth.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:35.503025+00:00
-- url     : https://prove2.me/theorems/089506a7-b404-5906-b7b3-c07baadc9fd5
-- title:
--   Proposition 4.1 (One-copy spectral control): (56) and the three-case bound (57) on $H_{\min,p}(\Phi_F)$
-- statement:
--   Let $k\ge1,\gamma\ge2,r\ge1$, let $\pi:G\to O(n)$ be a real orthogonal representation, $W_s=\pi(g_s)$, and $F\in M_n(\mathbb R)$ with $F=F^T$, $0\preceq F\preceq I_n$. Suppose $C,B\ge0$ satisfy (54) for every $A\in\mathcal A_D$ and $z\in\mathbb C^D$, and set $a_0=1+C^2/D$, $b_0=1+B$ (55). Then every output state $\rho\in\Phi_F(\mathcal D(\mathbb C^n))$ satisfies
--   $$\Big\|\rho-\frac{I_D}D\Big\|_{HS}\le\frac CD,\qquad\mathrm{Tr}\rho^2\le\frac{a_0}D,\qquad\|\rho\|\le\frac{b_0}D,\qquad(56)$$
--   and
--   $$H_{\min,p}(\Phi_F)\ge\begin{cases}\log D-\log a_0,&0<p\le2,\\ \log D-\dfrac{\log a_0+(p-2)\log b_0}{p-1},&2<p<\infty,\\ \log D-\log b_0,&p=\infty.\end{cases}\qquad(57)$$
--
--   Differences from the source:
--   - encoding: H_min,p(Φ) as a minimum over D(C^n) → infimum (sInf) of the output-entropy set over all states; reason: the set is nonempty and bounded below by 0, so its infimum is the minimum the paper says is attained
--   - encoding: π : G → O(n) with input states in D(C^n) → [Nonempty ι] (n ≥ 1); reason: excludes only n = 0, where D(C^0) is empty and the minimum in H_min,p is undefined
--   - encoding: Tr ρ² and τ_n of complex matrices (real numbers) → real part of the complex trace; reason: the traces are real; the real part is the value
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 4.1, p. 14

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 4.1 (One-copy spectral control)**, arXiv:2610.06533v1, p. 14.
Let `π : G → O(n)` be a real orthogonal representation of `G = (F_k^γ)^r` (48), `W_s = π(g_s)`, and
`F ∈ M_n(ℝ)` with `F = Fᵀ`, `0 ⪯ F ⪯ Iₙ`. Suppose `C, B ≥ 0` satisfy (54) for every `A ∈ A_D` and
`z ∈ ℂ^D`, and set `a₀ = 1 + C²/D`, `b₀ = 1 + B` (55). Then every output state
`ρ ∈ Φ_F(D(ℂⁿ))` satisfies `‖ρ − I_D/D‖_HS ≤ C/D`, `Tr ρ² ≤ a₀/D`, `‖ρ‖ ≤ b₀/D` (56), and
`H_min,p(Φ_F) ≥ log D − log a₀` (`0 < p ≤ 2`),
`≥ log D − (log a₀ + (p − 2) log b₀)/(p − 1)` (`2 < p < ∞`), `≥ log D − log b₀` (`p = ∞`) (57). -/
theorem proposition_4_1 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k γ r : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) (hr : 1 ≤ r)
    (π : G k γ r →* Matrix.orthogonalGroup ι ℝ)
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (h54 : Compress (brOf π) F C B) :
    let D : ℝ := Fintype.card (Br k γ r)
    let a0 : ℝ := 1 + C ^ 2 / D
    let b0 : ℝ := 1 + B
    let Φ := chanForm (brOf π) F
    (∀ X : Matrix ι ι ℂ, IsState X →
        hsNorm (Φ X - ((D : ℂ))⁻¹ • (1 : Matrix (Br k γ r) (Br k γ r) ℂ)) ≤ C / D ∧
        ((Φ X * Φ X).trace).re ≤ a0 / D ∧
        opNorm (Φ X) ≤ b0 / D) ∧
    (∀ p : ℝ, 0 < p → p ≤ 2 → Real.log D - Real.log a0 ≤ Hmin Φ (p : WithTop ℝ)) ∧
    (∀ p : ℝ, 2 < p →
        Real.log D - (Real.log a0 + (p - 2) * Real.log b0) / (p - 1) ≤ Hmin Φ (p : WithTop ℝ)) ∧
    Real.log D - Real.log b0 ≤ Hmin Φ ⊤ := by sorry

end RenyiGapFreeGirth
