-- Prove2me | Theorems.hex_0f.hex_c5.Thm_TomamichelThesis_UCR_theorem_7_2
-- name    : TomamichelThesis.UCR.theorem_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:54.585986+00:00
-- url     : https://prove2.me/theorems/0fc585cb-d18c-574f-a019-2dcb38314ee9
-- title:
--   Theorem 7.2 (Generalized UCR) — H^ε_min(X|KB) + H^ε_max(Y|KC) ≥ log 1/c_K and the effective-overlap bound (7.19) (corrected: c_K squared; Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon\ge0$, $\bar\varepsilon>0$ and $\rho\in\mathcal S_\le(\mathcal H_{ABC})$ with $\varepsilon<\sqrt{\operatorname{tr}\rho}$. Let $\mathcal X=\{M_x\}$, $\mathcal Y=\{N_y\}$ be POVMs on $\mathcal H_A$ and $\mathcal K=\{P^k\}$ a projective measurement on $\mathcal H_A$. Then
--   $$H^\varepsilon_{\min}(X|KB)_\rho+H^\varepsilon_{\max}(Y|KC)_\rho\ge\log\frac1{c_{\mathcal K}}\qquad(7.18)$$
--   and, whenever $2\varepsilon+\bar\varepsilon<\sqrt{\operatorname{tr}\rho}$,
--   $$H^{2\varepsilon+\bar\varepsilon}_{\min}(X|KB)_\rho+H^\varepsilon_{\max}(Y|KC)_\rho\ge\log\frac1{c^*_{\mathcal K}}-\log\frac2{\bar\varepsilon^2},\qquad(7.19)$$
--   with $c_{\mathcal K}=\max_{k,x,y}\|\sqrt{M_x}P^k\sqrt{N_y}\|_\infty^2$ and $c^*_{\mathcal K}=\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|\sum_yP^kN_yP^kM_xP^kN_yP^k\|_\infty$. The post-measurement states (7.16), (7.17) are $\rho_{XKB}=\sum_{x,k}|x\rangle\langle x|\otimes|k\rangle\langle k|\otimes\operatorname{tr}_{AC}(\sqrt{M_x}P^k\rho_{ABC}P^k\sqrt{M_x})$ and $\rho_{YKC}=\sum_{y,k}|y\rangle\langle y|\otimes|k\rangle\langle k|\otimes\operatorname{tr}_{AB}(\sqrt{N_y}P^k\rho_{ABC}P^k\sqrt{N_y})$. Logarithms are binary.
--
--   Differences from the source:
--   - correction: $c_{\mathcal K}:=\max_{k,x,y}\|\sqrt{M_x}P^k\sqrt{N_y}\|_\infty$ (no square) → `kOverlap M N P = ⨆ k, ⨆ x, ⨆ y, opNorm (√M_x * P k * √N_y) ^ 2`; reason: typo (page image PDF 120 checked): the overlap of Definition 7.1 is squared; the proof (p. 116) bounds the trace term by $\max_{x,y}\|\sqrt{N_y}P^k\sqrt{M_x}\|_\infty^2$ and gets $\operatorname{tr}\tilde\omega_{KB}\le c_{\mathcal K}$; Corollary 7.4's proof (p. 119) identifies $c_{\mathcal K}$ with $c_f=\max_\vartheta c(\mathcal Z^\vartheta,\mathcal Z^{f(\vartheta)})$ (squared); with $\mathcal K=\{1\}$ the printed form would give only $\frac12\log1/c(\mathcal X,\mathcal Y)$, half of Result 7 (p. 108). Since $c_{\mathcal K}\le1$, the corrected bound implies the printed one; excludes nothing
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of Chapter 7 (e.g. (7.22), p. 115) uses this reading. Excludes nothing
--   - encoding: $\varepsilon\ge0$, $\bar\varepsilon>0$, smoothing parameters $\varepsilon$ and $2\varepsilon+\bar\varepsilon$ → hypothesis `ε < √(tr ρ)`; (7.19) under the premise `2 * ε + εbar < √(tr ρ)`; reason: standing assumption of Section 5.2.1 (p. 73): the ball $B^\varepsilon(\rho)$ and the smooth entropies are defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; the post-measurement states have the same trace as $\rho$ (the POVMs and $\mathcal K$ sum to $1$), so the condition only excludes cases where a printed quantity is undefined
--   - encoding: $\operatorname{tr}(P^k\rho)$ for $\rho=\rho_{ABC}$ and $P^k$ on $\mathcal H_A$ → `(P k * margA ρ).trace.re`, $\operatorname{tr}(P^k\rho_A)$; reason: $\operatorname{tr}((P^k\otimes1_{BC})\rho_{ABC})=\operatorname{tr}(P^k\rho_A)$, as in (7.32) ($\operatorname{tr}_A(P^k\rho_{AB})$); same value
--   - encoding: $\max_{k,x,y}$, $\max_x$ → iterated real `⨆` over the finite outcome types; reason: finite nonempty outcome sets; the supremum is the maximum
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Theorem 7.2, p. 114

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Theorem 7.2** (Generalized UCR), arXiv:1203.2142v2, p. 114. Let `ε ≥ 0`, `ε̄ > 0` and
`ρ ∈ S≤(H_ABC)`, `X = {M_x}`, `Y = {N_y}` POVMs on `H_A` and `K = {P^k}` a projective measurement
on `H_A`. Then the post-measurement states (7.16) and (7.17) satisfy (for `ε < √tr ρ`)
`H^ε_min(X|KB)_ρ + H^ε_max(Y|KC)_ρ ≥ log 1/c_K` (7.18) and (for `2ε + ε̄ < √tr ρ`)
`H^{2ε+ε̄}_min(X|KB)_ρ + H^ε_max(Y|KC)_ρ ≥ log 1/c*_K − log 2/ε̄²` (7.19), with the `K`-overlap
`c_K = max_{k,x,y} ‖√M_x P^k √N_y‖∞²` (squared, as in Definition 7.1) and the effective
`K`-overlap `c*_K = ∑_k tr(P^k ρ) max_x ‖∑_y P^k N_y P^k M_x P^k N_y P^k‖∞`. -/
theorem theorem_7_2 {a b c x y κ : Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype x] [Fintype y] [Fintype κ]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq x] [DecidableEq y] [DecidableEq κ]
    (ε εbar : ℝ) (hε : 0 ≤ ε) (hεbar : 0 < εbar)
    (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ)
    (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) (P : κ → Matrix a a ℂ)
    (hM : IsPOVM M) (hN : IsPOVM N) (hP : IsProjMeas P)
    (hερ : ε < Real.sqrt ρ.trace.re) :
    smoothHmin ε (postXKB M P ρ) + smoothHmax ε (postYKC N P ρ) ≥
        Real.logb 2 (1 / kOverlap M N P) ∧
      (2 * ε + εbar < Real.sqrt ρ.trace.re →
        smoothHmin (2 * ε + εbar) (postXKB M P ρ) + smoothHmax ε (postYKC N P ρ) ≥
          Real.logb 2 (1 / effKOverlap M N P (margA ρ)) - Real.logb 2 (2 / εbar ^ 2)) := by sorry

end TomamichelThesis.UCR
