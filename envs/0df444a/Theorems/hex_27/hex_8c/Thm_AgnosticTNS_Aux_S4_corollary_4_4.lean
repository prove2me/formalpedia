-- Prove2me | Theorems.hex_27.hex_8c.Thm_AgnosticTNS_Aux_S4_corollary_4_4
-- name    : AgnosticTNS.Aux.S4.corollary_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:20.370229+00:00
-- url     : https://prove2.me/theorems/278c0272-8526-55e4-b8ac-64cf564ba183
-- title:
--   Corollary 4.4: approximate disentangling of a subnormalised branch, $\|(P_AU\otimes I)\Psi\|^2\ge\mu-2\eta$
-- statement:
--   This is Corollary 4.4 (approximate disentangling of a subnormalised branch), the form of Lemma 4.3 used in the iterative algorithms.
--
--   Let $d\ge2$, let $\mathcal H_S=(\mathbb C^d)^{\otimes m}$ be the space of $m=|S|$ qudits and $\mathcal H_B$ a finite-dimensional space. Let $|\Psi\rangle\in\mathcal H_S\otimes\mathcal H_B$ be a subnormalised pure state, and write
--   $$
--   \mu=\langle\Psi|\Psi\rangle,\qquad \tau_S=\operatorname{tr}_B\big[|\Psi\rangle\langle\Psi|\big].
--   $$
--   Assume $\mu>0$ and $\operatorname{rank}(\tau_S)\le r$, and let $\hat\tau_S\succeq0$ satisfy $\|\tau_S-\hat\tau_S\|_1\le\eta$. Let $W$ be the span of eigenvectors of $\hat\tau_S$ for its $r$ largest eigenvalues. Let $A\subseteq S$ satisfy $d^{|S|-|A|}\ge r$, and let $U$ be a unitary on $\mathcal H_S$ with
--   $$
--   UW\subseteq|0^{|A|}\rangle_A\otimes(\mathbb C^d)^{\otimes(|S|-|A|)} .
--   $$
--   Put $P_A=|0^{|A|}\rangle\langle0^{|A|}|_A\otimes I_{S\setminus A}$. Then:
--
--   1. $\|(P_AU\otimes I_B)|\Psi\rangle\|^2\ge\mu-2\eta$ (Eq. (4.26)).
--   2. For the normalised state $|\psi\rangle=|\Psi\rangle/\sqrt\mu$ and $p=\|(P_AU\otimes I_B)|\psi\rangle\|^2$, we have $p\ge1-2\eta/\mu$ (Eq. (4.29)).
--   3. If $\eta<\mu/2$, the normalised postselected state $|\psi'\rangle=(P_AU\otimes I_B)|\psi\rangle/\sqrt p$ satisfies (Eq. (4.31))
--   $$
--   \big\|(U\otimes I_B)|\psi\rangle\langle\psi|(U^\dagger\otimes I_B)-|\psi'\rangle\langle\psi'|\big\|_1\le2\sqrt{\frac{2\eta}{\mu}} .
--   $$
--
--   The corollary says that a unitary which maps the estimated top eigenspace into the subspace where $A$ is fixed to $|0\rangle$ can be followed by postselection on $|0\rangle_A$ at a cost of at most $2\eta$ in squared branch norm, and that the postselected state is close to the rotated one in trace distance.
--
--   **Formalization Note** $\mathcal H_S$ has basis $\mathrm{Fin}\,m\to\mathrm{Fin}\,d$ and $\mathcal H_B$ is indexed by a finite type $\beta$; vectors on $\mathcal H_S\otimes\mathcal H_B$ are functions on pairs, and $X\otimes I_B$ is `Matrix.kronecker X 1`. The partial trace is `WildeQIT.partialTraceRight`, the trace norm is `WildeQIT.traceNorm`, $P_A$ is `zeroProj A`, and "$W$ is the top-$r$ eigenspan" is `AgnosticTNS.IsTopSpan τh r W`. The inclusion $UW\subseteq|0\rangle_A\otimes\cdots$ says that $Uv$ vanishes at every basis configuration that is nonzero somewhere on $A$, for all $v\in W$. The quantities $\mu$, $|\psi\rangle$, $p$ and $|\psi'\rangle$ are variables with defining equations.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States, STOC 2027 submission #1106 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1106.pdf), pp. 30–31, Corollary 4.4, Eqs. (4.20)–(4.31)

import Mathlib
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_0e.hex_35.Def_AgnosticTNS_zeroProj
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.S4
theorem corollary_4_4 {m d : ℕ} (hd : 2 ≤ d) {β : Type} [Fintype β] [DecidableEq β]
    (Ψ : (Fin m → Fin d) × β → ℂ) (μ : ℝ) (hμdef : μ = ∑ x, ‖Ψ x‖ ^ 2) (hμ : 0 < μ)
    (r : ℕ) (hrank : (WildeQIT.partialTraceRight (vecMulVec Ψ (star Ψ))).rank ≤ r)
    (τh : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) (hτh : τh.PosSemidef) (η : ℝ)
    (hη : WildeQIT.traceNorm (WildeQIT.partialTraceRight (vecMulVec Ψ (star Ψ)) - τh) ≤ η)
    (W : Submodule ℂ ((Fin m → Fin d) → ℂ)) (hW : IsTopSpan τh r W)
    (A : Finset (Fin m)) (hA : r ≤ d ^ (m - A.card))
    (U : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin m → Fin d) ℂ)
    (hUW : ∀ v ∈ W, ∀ y : Fin m → Fin d, (∃ q ∈ A, (y q : ℕ) ≠ 0) → (U *ᵥ v) y = 0)
    (ψ : (Fin m → Fin d) × β → ℂ) (hψ : ψ = ((Real.sqrt μ : ℂ))⁻¹ • Ψ)
    (p : ℝ) (hp : p = ∑ x, ‖(Matrix.kronecker (zeroProj A * U) (1 : Matrix β β ℂ) *ᵥ ψ) x‖ ^ 2)
    (ψ' : (Fin m → Fin d) × β → ℂ)
    (hψ' : ψ' = ((Real.sqrt p : ℂ))⁻¹ •
      (Matrix.kronecker (zeroProj A * U) (1 : Matrix β β ℂ) *ᵥ ψ)) :
    μ - 2 * η ≤ ∑ x, ‖(Matrix.kronecker (zeroProj A * U) (1 : Matrix β β ℂ) *ᵥ Ψ) x‖ ^ 2 ∧
    1 - 2 * η / μ ≤ p ∧
    (η < μ / 2 → WildeQIT.traceNorm (vecMulVec (Matrix.kronecker U (1 : Matrix β β ℂ) *ᵥ ψ)
        (star (Matrix.kronecker U (1 : Matrix β β ℂ) *ᵥ ψ)) - vecMulVec ψ' (star ψ')) ≤
      2 * Real.sqrt (2 * η / μ)) := by sorry
end AgnosticTNS.Aux.S4
