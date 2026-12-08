-- Prove2me | Theorems.hex_3c.hex_59.Thm_TomamichelThesis_UCR_corollary_7_6
-- name    : TomamichelThesis.UCR.corollary_7_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:36:30.69342+00:00
-- url     : https://prove2.me/theorems/3c59739f-4aa2-5141-9db5-e7f3b72fc4a0
-- title:
--   Corollary 7.6 — n-round QKD uncertainty relations with c(Z⁰,Z¹) and, for i.i.d. marginals, c*(ρ_A,Z⁰,Z¹) (corrected: H_BE read as H_BC; Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon\ge0$, $\bar\varepsilon>0$, $n\in\mathbb N$ and $\rho\in\mathcal S_\le(\mathcal H_A^{\otimes n}\otimes\mathcal H_{BC})$ with $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and let $\mathcal Z^0=\{L^0_z\}$, $\mathcal Z^1=\{L^1_z\}$ be two POVMs on $\mathcal H_A$ (common outcome set). Measuring the product POVM (7.37), $\mathcal Z=\{\sum_{\vartheta^n}|\vartheta^n\rangle\langle\vartheta^n|\otimes\bigotimes_iL^{\vartheta_i}_{z_i}\}_{z^n}$, in a uniform and independent basis $\Theta^n\in\{0,1\}^n$ gives the state (7.38)
--   $\rho_{\Theta^nZ^nBC}=\sum_{\vartheta^n,z^n}2^{-n}|\vartheta^n\rangle\langle\vartheta^n|\otimes|z^n\rangle\langle z^n|\otimes\operatorname{tr}_{A^n}\big(\bigotimes_i\sqrt{L^{\vartheta_i}_{z_i}}\,\rho_{A^nBC}\bigotimes_i\sqrt{L^{\vartheta_i}_{z_i}}\big)$. It satisfies
--   $$H^\varepsilon_{\min}(Z^n|\Theta^nB)_\rho+H^\varepsilon_{\max}(Z^n|\Theta^nC)_\rho\ge n\log\frac1{c(\mathcal Z^0,\mathcal Z^1)}.$$
--   Furthermore, if the marginal $\rho_{A^n}=\rho_A^{\otimes n}$ is of i.i.d. product form with $\rho_A\in\mathcal S_\le(\mathcal H_A)$ and $2\varepsilon+\bar\varepsilon<\sqrt{\operatorname{tr}\rho}$, then
--   $$H^{2\varepsilon+\bar\varepsilon}_{\min}(Z^n|\Theta^nB)_\rho+H^\varepsilon_{\max}(Z^n|\Theta^nC)_\rho\ge n\log\frac1{c^*(\rho_A,\mathcal Z^0,\mathcal Z^1)}-\log\frac2{\bar\varepsilon^2}.$$
--   Here $c$ is the overlap (Definition 7.1) and $c^*(\rho_A,\mathcal X,\mathcal Y)=\min_{\mathcal K}\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|P^k\sum_yN_yM_xN_y\|_\infty$, the minimum over all projective measurements $\mathcal K=\{P^k\}$ on $\mathcal H_A$ with $M_xP^k=P^kM_x$ and $N_yP^k=P^kN_y$ for all $x,y,k$ (Definition 7.2). Logarithms are binary.
--
--   Differences from the source:
--   - correction: $\rho\in\mathcal S_\le(\mathcal H_A^{\otimes n}\otimes\mathcal H_{BE})$ → `ρ : Matrix (((Fin n → a) × b) × c) …` on $\mathcal H_A^{\otimes n}\otimes\mathcal H_{BC}$; reason: typo (page image PDF 127 checked): the corollary conditions on $B$ and $C$ and uses (7.38) with $\rho_{A^nBC}$; no system $E$ appears anywhere in Section 7.4. Excludes nothing
--   - reading: (7.38) displays $\sum_{\vartheta^n}2^{-n}|\vartheta^n\rangle\langle\vartheta^n|\otimes\operatorname{tr}_{A^n}(\cdots)$ without the register $|z^n\rangle\langle z^n|$ although the state is named $\rho_{\Theta^nZ^nBC}$ → `qkdZΘB`, `qkdZΘC`: $\sum_{z^n,\vartheta^n}2^{-n}|z^n\rangle\langle z^n|\otimes|\vartheta^n\rangle\langle\vartheta^n|\otimes\operatorname{tr}(\cdots)$; reason: the outcome register $Z^n$ is named in the subscript and in the entropies $H(Z^n|\Theta^n\cdot)$; (7.35), of which (7.38) is the special case (p. 121), carries $\sum_z|z\rangle\langle z|$
--   - encoding: $\Theta^n\in\{0,1\}^n$, $\mathcal Z^0,\mathcal Z^1$ with outcome strings $z^n$, $\bigotimes_i$ → `Fin n → Fin 2`, a family `L : Fin 2 → z → Matrix a a ℂ` with `IsPOVM (L 0)`, `IsPOVM (L 1)`, `piKron` on `Fin n → a`; reason: same instances; (7.37) needs a common outcome set for $z^n$
--   - encoding: 'if the marginal $\rho_{A^n}=\rho_A^{\otimes n}$ is of i.i.d. product form' → `∀ ρA, IsSubnormalized ρA → margA ρ = piKron (fun _ => ρA) → …`; reason: $c^*(\rho_A,\cdot,\cdot)$ is defined for $\rho_A\in\mathcal S_\le(\mathcal H_A)$ (Definition 7.2); the clause holds for every such factor
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of Chapter 7 (e.g. (7.22), p. 115) uses this reading. Excludes nothing
--   - encoding: $\varepsilon\ge0$, $\bar\varepsilon>0$, smoothing parameters $\varepsilon$ and $2\varepsilon+\bar\varepsilon$ → hypothesis `ε < √(tr ρ)`; the i.i.d. clause under the premise `2 * ε + εbar < √(tr ρ)`; reason: standing assumption of Section 5.2.1 (p. 73): the ball $B^\varepsilon(\rho)$ and the smooth entropies are defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; the post-measurement states have the same trace as $\rho$ (the POVMs and $\mathcal K$ sum to $1$), so the condition only excludes cases where a printed quantity is undefined
--   - encoding: $\min_{\mathcal K}$ in the effective overlap (Definition 7.2) over projective measurements commuting with $\mathcal X$ and $\mathcal Y$ → `effOverlap`: real `sInf` over all finite outcome types `κ : Type` and projective measurements `P : κ → Matrix a a ℂ` with `MeasCommute M P`, `MeasCommute N P`; reason: the set is nonempty ($\mathcal K=\{1_A\}$) and bounded below by $0$; the objective is continuous on the compact set of commuting projective measurements (zero projectors add nothing), so the infimum is the attained minimum
--   - encoding: $\max_{x,y}$ in the overlap (Definition 7.1) → iterated real `⨆` over the finite outcome types; reason: the outcome sets are finite and nonempty (a POVM on a nonzero space has an outcome), so the iterated supremum is the maximum
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Corollary 7.6, p. 121

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements
import Definitions.hex_12.hex_b0.Def_TomamichelThesis_UCR_BasisChoice

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Corollary 7.6**, arXiv:1203.2142v2, p. 121. Let `ε ≥ 0`, `ε̄ > 0`, `n ∈ ℕ` and
`ρ ∈ S≤(H_A^{⊗n} ⊗ H_BC)` (with `ε < √tr ρ`), and let `Z^0 = {L 0 z}`, `Z^1 = {L 1 z}` be two POVMs
on `H_A`. Then the post-measurement state (7.38) of the product measurement (7.37) in a uniform
and independent basis `Θ^n` satisfies
`H^ε_min(Z^n|Θ^nB)_ρ + H^ε_max(Z^n|Θ^nC)_ρ ≥ n log 1/c(Z^0, Z^1)`; and if the marginal
`ρ_{A^n} = ρ_A^{⊗n}` is of i.i.d. product form (`ρ_A ∈ S≤(H_A)`) and `2ε + ε̄ < √tr ρ`, then
`H^{2ε+ε̄}_min(Z^n|Θ^nB)_ρ + H^ε_max(Z^n|Θ^nC)_ρ ≥ n log 1/c*(ρ_A, Z^0, Z^1) − log 2/ε̄²`. -/
theorem corollary_7_6 {n : ℕ} {a b c z : Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype z]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq z]
    (ε εbar : ℝ) (hε : 0 ≤ ε) (hεbar : 0 < εbar)
    (ρ : Matrix (((Fin n → a) × b) × c) (((Fin n → a) × b) × c) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ)
    (hερ : ε < Real.sqrt ρ.trace.re)
    (L : Fin 2 → z → Matrix a a ℂ) (hL0 : IsPOVM (L 0)) (hL1 : IsPOVM (L 1)) :
    smoothHmin ε (qkdZΘB L ρ) + smoothHmax ε (qkdZΘC L ρ) ≥
        (n : ℝ) * Real.logb 2 (1 / overlap (L 0) (L 1)) ∧
      ∀ ρA : Matrix a a ℂ, TomamichelThesis.MinMax.IsSubnormalized ρA → margA ρ = piKron (fun _ => ρA) →
        2 * ε + εbar < Real.sqrt ρ.trace.re →
        smoothHmin (2 * ε + εbar) (qkdZΘB L ρ) + smoothHmax ε (qkdZΘC L ρ) ≥
          (n : ℝ) * Real.logb 2 (1 / effOverlap ρA (L 0) (L 1)) -
            Real.logb 2 (2 / εbar ^ 2) := by sorry

end TomamichelThesis.UCR
