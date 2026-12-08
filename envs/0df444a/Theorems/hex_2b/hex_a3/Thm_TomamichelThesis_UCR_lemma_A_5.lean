-- Prove2me | Theorems.hex_2b.hex_a3.Thm_TomamichelThesis_UCR_lemma_A_5
-- name    : TomamichelThesis.UCR.lemma_A_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:44.596062+00:00
-- url     : https://prove2.me/theorems/2ba3fab5-2ffa-5c5b-82e8-19493ac634f4
-- title:
--   Lemma A.5 — a projector Π_AC with ΠρΠ ∈ B^ε_p(ρ) and S_min(ρ̃_AB‖1_A⊗ρ_B) ≥ H_min(A|B)_ρ − log(2/ε²) for pure ρ_ABC
-- statement:
--   Let $\varepsilon>0$ and $\rho\in\mathcal S_\le(\mathcal H_{ABC})$ be pure, with $\varepsilon<\sqrt{\operatorname{tr}\rho}$. Then there exists a projector $\Pi_{AC}$ on $\mathcal H_{AC}$ such that $\tilde\rho=\Pi\rho\Pi$, $\Pi=\Pi_{AC}\otimes1_B$, lies in $B^\varepsilon_{\mathrm p}(\rho)=\{\tau\in B^\varepsilon(\rho):\operatorname{rank}\tau=1\}$ and
--   $$S_{\min}(\tilde\rho_{AB}\|1_A\otimes\rho_B)\ge H_{\min}(A|B)_\rho-\log\frac2{\varepsilon^2},$$
--   where $S_{\min}(A\|B)=\sup\{\lambda:A\le2^{-\lambda}B\}$ (Eq. (6.10)) and $B^\varepsilon(\rho)=\{\tau\in\mathcal S_\le:P(\tau,\rho)\le\varepsilon\}$ is the purified-distance ball. Logarithms are binary.
--
--   Differences from the source:
--   - encoding: $\tilde\rho\in B^\varepsilon_{\mathrm p}(\rho)$, the ball of pure states $\{\tau\in B^\varepsilon(\rho):\operatorname{rank}\tau=1\}$ (Definition 5.1, p. 73) → `onAC Q * ρ * onAC Q ∈ epsBall ε ρ ∧ IsPure (onAC Q * ρ * onAC Q)`; reason: `IsPure` says rank at most one and membership in `epsBall` (sub-normalized, so nonzero) excludes rank zero; same instances
--   - encoding: $\varepsilon>0$ → `0 < ε` and `ε < √(tr ρ)`; reason: standing assumption of Section 5.2.1 (p. 73): the ball $B^\varepsilon(\rho)$ and the smooth entropies are defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; the post-measurement states have the same trace as $\rho$ (the POVMs and $\mathcal K$ sum to $1$), so the condition only excludes cases where a printed quantity is undefined
--   - encoding: $\Pi_{AC}$ acting on $\mathcal H_{ABC}$ and the state $\Pi\rho\Pi$ → `onAC Q = Q ⊗ 1_B` (reindexed to `(a × b) × c`), `IsProjector Q` ($Q^\dagger=Q$, $Q^2=Q$); reason: the projector on $AC$ acts as $\Pi_{AC}\otimes1_B$; same instances
--   - encoding: $\rho$ pure → `IsPure ρ`: $\rho=|\psi\rangle\langle\psi|$ for a vector $\psi$ (`Matrix.vecMulVec ψ (star ψ)`); reason: a pure (rank-one) positive operator is $|\psi\rangle\langle\psi|$; with $\rho\in\mathcal S_\le$, $0<\|\psi\|^2\le1$; same instances
--   - encoding: $S_{\min}(A\|B)=\sup\{\lambda:A\le2^{-\lambda}B\}$ (Eq. (6.10), p. 94) → `Smin A B : EReal`, the supremum of the qualifying $\lambda$ in the extended reals ($\bot$ when none qualifies); reason: the supremum of an empty set is $-\infty$ in the thesis's convention; a real `sSup` would give $0$ there; same values otherwise
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma A.5, p. 155

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Lemma A.5**, arXiv:1203.2142v2, p. 155. Let `ε > 0` and `ρ ∈ S≤(H_ABC)` be pure (with
`ε < √tr ρ`, so that the ball `B^ε(ρ)` is defined). Then there exists a projector `Π_AC` on
`H_AC` such that `ρ̃ = Π ρ Π` (with `Π = Π_AC ⊗ 1_B`) lies in the ball of pure states
`B^ε_p(ρ) = {τ ∈ B^ε(ρ) : rank τ = 1}` (Definition 5.1) and
`S_min(ρ̃_AB ‖ 1_A ⊗ ρ_B) ≥ H_min(A|B)_ρ − log(2/ε²)`. -/
theorem lemma_A_5 {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (ε : ℝ) (hε : 0 < ε) (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ)
    (hpure : IsPure ρ) (hερ : ε < Real.sqrt ρ.trace.re) :
    ∃ Q : Matrix (a × c) (a × c) ℂ, IsProjector Q ∧
      onAC Q * ρ * onAC Q ∈ epsBall ε ρ ∧ IsPure (onAC (b := b) Q * ρ * onAC Q) ∧
      Smin (WildeQIT.partialTraceRight (onAC (b := b) Q * ρ * onAC Q))
          ((1 : Matrix a a ℂ) ⊗ₖ margB ρ) ≥
        ((Hmin (WildeQIT.partialTraceRight ρ) - Real.logb 2 (2 / ε ^ 2) : ℝ) : EReal) := by sorry

end TomamichelThesis.UCR
