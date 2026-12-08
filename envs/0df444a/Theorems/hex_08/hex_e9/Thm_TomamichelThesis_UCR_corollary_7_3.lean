-- Prove2me | Theorems.hex_08.hex_e9.Thm_TomamichelThesis_UCR_corollary_7_3
-- name    : TomamichelThesis.UCR.corollary_7_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:57.691867+00:00
-- url     : https://prove2.me/theorems/08e98b83-e090-5642-8d66-de36008c728c
-- title:
--   Corollary 7.3 — H^{2ε′+ε}_min(X|B) + H^{ε′}_max(Y|C) ≥ log 1/c*(ρ_A,X,Y) − log 2/ε² (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon>0$, $\varepsilon'\ge0$, $\rho\in\mathcal S_\le(\mathcal H_{ABC})$ with $2\varepsilon'+\varepsilon<\sqrt{\operatorname{tr}\rho}$, and $\mathcal X=\{M_x\}$, $\mathcal Y=\{N_y\}$ two POVMs on $\mathcal H_A$. Then
--   $$H^{2\varepsilon'+\varepsilon}_{\min}(X|B)_\rho+H^{\varepsilon'}_{\max}(Y|C)_\rho\ge\log\frac1{c^*(\rho_A,\mathcal X,\mathcal Y)}-\log\frac2{\varepsilon^2},$$
--   where $c^*(\rho_A,\mathcal X,\mathcal Y)=\min_{\mathcal K}\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|P^k\sum_yN_yM_xN_y\|_\infty$, the minimum over all projective measurements $\mathcal K=\{P^k\}$ on $\mathcal H_A$ with $M_xP^k=P^kM_x$ and $N_yP^k=P^kN_y$ for all $x,y,k$ (Definition 7.2). The post-measurement states are $\rho_{XB}=\sum_x|x\rangle\langle x|\otimes\operatorname{tr}_{AC}(\sqrt{M_x}\rho_{ABC}\sqrt{M_x})$ and $\rho_{YC}=\sum_y|y\rangle\langle y|\otimes\operatorname{tr}_{AB}(\sqrt{N_y}\rho_{ABC}\sqrt{N_y})$ (marginals of (7.6), (7.7))). Logarithms are binary.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of Chapter 7 (e.g. (7.22), p. 115) uses this reading. Excludes nothing
--   - encoding: $\varepsilon>0$, $\varepsilon'\ge0$, smoothing parameters $2\varepsilon'+\varepsilon$ and $\varepsilon'$ → `0 < ε`, `0 ≤ ε'` and `2 * ε' + ε < √(tr ρ)`; reason: standing assumption of Section 5.2.1 (p. 73): the ball $B^\varepsilon(\rho)$ and the smooth entropies are defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; the post-measurement states have the same trace as $\rho$ (the POVMs and $\mathcal K$ sum to $1$), so the condition only excludes cases where a printed quantity is undefined
--   - encoding: $\min_{\mathcal K}$ in the effective overlap (Definition 7.2) over projective measurements commuting with $\mathcal X$ and $\mathcal Y$ → `effOverlap`: real `sInf` over all finite outcome types `κ : Type` and projective measurements `P : κ → Matrix a a ℂ` with `MeasCommute M P`, `MeasCommute N P`; reason: the set is nonempty ($\mathcal K=\{1_A\}$) and bounded below by $0$; the objective is continuous on the compact set of commuting projective measurements (zero projectors add nothing), so the infimum is the attained minimum
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Corollary 7.3, p. 118

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Corollary 7.3**, arXiv:1203.2142v2, p. 118. Let `ε > 0`, `ε′ ≥ 0`, `ρ ∈ S≤(H_ABC)` (with
`2ε′ + ε < √tr ρ`) and `X = {M_x}`, `Y = {N_y}` two POVMs on `H_A`. Then the post-measurement
states (7.6) and (7.7) satisfy
`H^{2ε′+ε}_min(X|B)_ρ + H^{ε′}_max(Y|C)_ρ ≥ log 1/c*(ρ_A, X, Y) − log 2/ε²`. -/
theorem corollary_7_3 {a b c x y : Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype x] [Fintype y]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq x] [DecidableEq y]
    (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 ≤ ε')
    (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ)
    (hερ : 2 * ε' + ε < Real.sqrt ρ.trace.re)
    (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) (hM : IsPOVM M) (hN : IsPOVM N) :
    smoothHmin (2 * ε' + ε) (postXB M ρ) + smoothHmax ε' (postYC N ρ) ≥
      Real.logb 2 (1 / effOverlap (margA ρ) M N) - Real.logb 2 (2 / ε ^ 2) := by sorry

end TomamichelThesis.UCR
