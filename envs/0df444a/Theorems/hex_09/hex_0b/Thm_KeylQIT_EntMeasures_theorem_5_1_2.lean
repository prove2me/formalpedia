-- Prove2me | Theorems.hex_09.hex_0b.Thm_KeylQIT_EntMeasures_theorem_5_1_2
-- name    : KeylQIT.EntMeasures.theorem_5_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:46.127489+00:00
-- url     : https://prove2.me/theorems/090bd146-69ea-5661-a966-8ba3e3b5982d
-- title:
--   Theorem 5.1.2 (corrected: $E_{vN}$ in bits) — $E_{vN}$ is the only entanglement measure on pure states satisfying Axioms E0–E5
-- statement:
--   Let $E_{vN}(\rho)=-\operatorname{tr}\big[\operatorname{tr}_{\mathcal H}\rho\,\log_2(\operatorname{tr}_{\mathcal H}\rho)\big]$ be the reduced von Neumann entropy (5.3), in bits. An entanglement measure on pure states is a family $E$ of real functions on the pure states $|\psi\rangle\langle\psi|$ ($\psi$ a unit vector) of all finite dimensional bipartite systems $\mathcal H\otimes\mathcal K$. Consider the Axioms E0–E5 for such an $E$, each read on the pure states it involves:
--
--   * **E0**: $E(|\psi\rangle\langle\psi|)\ge0$;
--   * **E1**: $E$ vanishes on separable pure states, and $E(|\psi\rangle\langle\psi|)\le E(|\Omega\rangle\langle\Omega|)=\log_2 d$ for pure states of $\mathbb C^d\otimes\mathbb C^d$ and maximally entangled $\Omega$;
--   * **E2**: $E(|\varphi\rangle\langle\varphi|)\le E(|\psi\rangle\langle\psi|)$ whenever an LOCC channel maps $|\psi\rangle\langle\psi|$ to $|\varphi\rangle\langle\varphi|$;
--   * **E3**: $E(\lambda\rho+(1-\lambda)\sigma)\le\lambda E(\rho)+(1-\lambda)E(\sigma)$ whenever $\rho$, $\sigma$ and $\lambda\rho+(1-\lambda)\sigma$ are pure, $0\le\lambda\le1$;
--   * **E4**: for unit vectors $\psi_N,\varphi_N\in\mathcal H_N\otimes\mathcal H_N$ with $\||\psi_N\rangle\langle\psi_N|-|\varphi_N\rangle\langle\varphi_N|\|_1\to0$, $\dfrac{E(|\psi_N\rangle\langle\psi_N|)-E(|\varphi_N\rangle\langle\varphi_N|)}{1+\log_2\dim\mathcal H_N}\to0$;
--   * **E5**: $E(\sigma\otimes\rho)=E(\sigma)+E(\rho)$ for pure states $\sigma,\rho$ of the same $\mathcal H\otimes\mathcal K$ (tensor factors reshuffled, Alice's first).
--
--   Then (i) $E_{vN}$ satisfies E0–E5 on pure states, and (ii) every entanglement measure $E$ on pure states satisfying E0–E5 equals $E_{vN}$: $E(|\psi\rangle\langle\psi|)=E_{vN}(|\psi\rangle\langle\psi|)$ for every unit vector $\psi$ of every finite dimensional $\mathcal H\otimes\mathcal K$.
--
--   Differences from the source:
--   - correction: E_vN(ρ) = −tr[tr_H ρ ln(tr_H ρ)] (5.3), natural logarithm → EvN with Real.logb 2 (entropy in bits); reason: Axiom E1 fixes E(ρ) = log₂ d on maximally entangled states; with ln, E_vN of a Bell state is ln 2 ≠ 1 = log₂ 2, so the ln-E_vN violates E1, and both 'E_vN satisfies E0–E5' and 'every E satisfying E0–E5 equals E_vN' fail (the base-2 E_vN satisfies them). The book counts entanglement in bits (p. 62, 'N pairs … should contain N bits'); excluded cases: none
--   - reading: E_vN is the only entanglement measure on pure states which satisfies Axioms E0 – E5 → a conjunction: PureAxiomsE0toE5 EvNFunctional, and every E with PureAxiomsE0toE5 E equals EvN on every pure state; reason: 'the only measure which satisfies' asserts that E_vN satisfies the axioms (claimed on p. 64: E0, E1, E3, E5b, and E2 via Nielsen) and that no other measure does
--   - reading: an entanglement measure on pure states satisfying Axioms E0 – E5 (axioms stated for all states on pp. 62–63) → PureAxiomsE0toE5: each axiom required at the pure states it involves (E1 on separable pure states and pure states of H ⊗ H; E2 for LOCC channels mapping a pure state to a pure state; E3 when the mixture is pure; E4 for sequences of pure states; E5 for pure states of the same H ⊗ K); reason: a measure on pure states has no value at mixed states, so the axioms can only be imposed where every state they mention is pure
--   - encoding: finite dimensional Hilbert spaces H, K; E a family of functions on the pure states of every H ⊗ K → H = ℂ^a, K = ℂ^b for finite types; E is a DHRUniq.BipartiteFunctional read only at |ψ⟩⟨ψ| (published ObliviousRSP.pureState) for unit ψ; reason: every finite dimensional Hilbert space is ℂ^a for a finite type; values of E at other matrices are never read
--   - encoding: tr_H ρ and log(tr_H ρ) in (5.3) → WildeQIT.partialTraceLeft ρ and the continuous functional calculus cfc (Real.logb 2); reason: Real.logb 2 0 = 0 gives the convention 0 log 0 = 0; the value is only used at states
--   - encoding: LOCC channel T in the Heisenberg picture (Subsection 3.2.6: chains of local instruments and parameter dependent operations, (3.55)), acting on states as T* → the published WildeQIT.EntManip.IsLOCC on maps of density matrices (Schrödinger picture): finite compositions of one-way rounds Σ_x F^x ⊗ G^x (an instrument on one side, a channel conditioned on its outcome on the other), intermediate dimensions arbitrary; reason: the chain (3.55) continued in both directions is a composition of such rounds, the earlier outcomes being kept in local classical registers; dropping particles is a partial trace, a channel with smaller output; T* is the Schrödinger dual of the unital T
--   - reading: 'If we allow Alice and Bob to drop some of their particles, i.e. the operations they perform need not be unital, we get a LOCC channel' (p. 36) → the LOCC channel is trace preserving (unital in the Heisenberg picture); only the branches of the instruments are trace non-increasing; reason: a channel is unital by Definition 2.3.1; Axiom E2 evaluates E at T(ρ), which must be a state, and (5.8), (5.11) compare T*(·) with normalized states
--   - encoding: separable state ρ = Σ_j λ_j ρ_j^{(1)} ⊗ ρ_j^{(2)}, λ_j > 0 (Definition 2.2.5) → IsSeparable: a density matrix equal to a finite sum Σ_{j<r} w_j • (ρA_j ⊗ₖ ρB_j) with w_j > 0 and density matrices ρA_j, ρB_j; reason: in finite dimension every convex decomposition can be taken finite (Carathéodory)
--   - encoding: maximally entangled Ω = d^{-1/2} Σ_j φ_j ⊗ ψ_j with orthonormal bases φ, ψ of H, d = dim H ((3.2)) → IsMaxEntVec Ω: Ω(x, y) = d^{-1/2} Σ_j U x j · V y j for unitary U, V, and Ω a unit vector; reason: the columns of a unitary are an orthonormal basis; the unit-vector clause only excludes the zero-dimensional space, where there is no state
--   - encoding: σ ⊗ ρ with tensor factors reshuffled (E5, p. 63) → bipTensor σ ρ on (a × a) × (b × b), Alice's factors first; reason: exactly the reshuffled tensor product
--   - encoding: sequence of Hilbert spaces H_N (E4) → H_N = ℂ^{h N} for a sequence of finite types h : ℕ → Type; reason: every finite dimensional H_N is of this form
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 5.1.2, p. 65

import Mathlib
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_58.hex_aa.Def_KeylQIT_EntMeasures_EvN
import Definitions.hex_d7.hex_12.Def_KeylQIT_EntMeasures_PureAxioms

namespace KeylQIT.EntMeasures

/-- **Theorem 5.1.2** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 5.1.2, p. 65; corrected: `E_vN` in bits). The reduced von
Neumann entropy `E_vN` is the only entanglement measure on pure states which satisfies Axioms
E0 – E5:

* `E_vN` (5.3), with `log₂`, satisfies Axioms E0 – E5 on pure states; and
* every entanglement measure `E` on pure states satisfying Axioms E0 – E5 coincides with `E_vN`
  on every pure state `|ψ⟩⟨ψ|` of every finite dimensional bipartite system.

An entanglement measure on pure states is a family of functions (published
`DHRUniq.BipartiteFunctional`) read only at pure states `|ψ⟩⟨ψ|`, `ψ` a unit vector; the axioms
on pure states are `PureAxiomsE0toE5`. -/
theorem theorem_5_1_2 :
    PureAxiomsE0toE5 EvNFunctional ∧
      ∀ E : DHRUniq.BipartiteFunctional, PureAxiomsE0toE5 E →
        ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
          DHRUniq.IsUnitVec ψ → E (ObliviousRSP.pureState ψ) = EvN (ObliviousRSP.pureState ψ) := by sorry

end KeylQIT.EntMeasures
