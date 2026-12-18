-- Prove2me | Theorems.hex_1a.hex_9c.Thm_ChainMapHierarchy_theorem_III_8
-- name    : ChainMapHierarchy.theorem_III_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:41:42.977767+00:00
-- url     : https://prove2.me/theorems/1a9c5f7a-c9b4-5d4f-ba5e-17ef535ed131
-- title:
--   Theorem III.8 — code surgery from a chain map $C[-1]^\bullet\to D_\bullet$ measures the logical $\bar Z_{\varphi_*([c])}$
-- statement:
--   Let $\varphi:C[-1]^\bullet\to D_\bullet$ be a chain map, i.e. a $(-1)$-cycle of $[C^\bullet,D_\bullet]$. Fix a basis $\{[c_i]\}$ of $H^{-1}(C)$ with cocycle representatives $c_i$, and a logical basis of $D$. Start from any state $\psi_{\rm anc}$ in the hypergraph cluster state space of $C$ and the logical basis state $|\bar s_D\rangle$. Apply $U^\varphi_{CZ}$, measure every qubit of $B(C_{-1})$ in the $X$ basis and every qubit of $B(C_0)$ in the $Z$ basis (Eq. (33)).
--
--   For every outcome string there are a Pauli correction $X_aZ_b$ on $D$, eigenvalue labels $\lambda_i\in\mathbb F_2$ and a scalar $c$ such that, for every $s_D$, the corrected post-measurement state of $D$ equals $c\,|\bar s_D\rangle$ if $\bar Z^D_{\varphi_*([c_i])}|\bar s_D\rangle=(-1)^{\lambda_i}|\bar s_D\rangle$ for all $i$, and $0$ otherwise. That is, the circuit implements the logical measurement $\prod_{[c]\in B(H^{-1}(C))}\bar M^D_{\varphi_*([c]),Z}$ of Eq. (34). The measured qubits of $C$ are left in a product state.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: projective measurements with random outcomes; the measured ancilla qubits are left in a product state → for every outcome string, the Kraus map $\langle b_m|\otimes 1$ of the single-qubit measurements in the stated bases (unnormalized; zero-probability outcomes give the zero vector); the measured qubits are left in the product of the measured eigenstates by this model; reason: this is the standard projective-measurement model; "product state of $C$" holds by construction
--   - encoding: the hypergraph cluster state of $C$ (Definition III.6) → any vector of the joint $+1$ eigenspace of the stabilizers of Eq. (31); reason: Definition III.6 defines the state by these stabilizers; a vector of the eigenspace is a multiple of the state (the zero vector makes the claim trivial)
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - encoding: a chain map $\varphi:C[-1]^\bullet\to D_\bullet$ → a $(-1)$-cycle of $[C^\bullet,D_\bullet]$; reason: the same data (p. 18)
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.8, p. 14 (restated p. 56)

import Mathlib
import Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.8** (Code surgery from chain maps), arXiv:2609.02999v1, p. 14 (restated p. 56).

Let `C`, `D` be based chain complexes over `𝔽₂`, `φ : C[-1]^• → D_•` a chain map (a `(-1)`-cycle of
`[C^•, D_•]`), `{[c_i]}` a basis of `H^{-1}(C)` with cocycle representatives `c_i`, and `LD` a
logical basis of `D`. Start from any state `ψ_anc` of the hypergraph cluster state space of `C`
and the logical basis state `|s̄_D⟩` of `D`, apply `U^φ_CZ`, measure every qubit of `B(C_{-1})` in
the `X` basis (outcomes `mX`) and every qubit of `B(C_0)` in the `Z` basis (outcomes `mZ`)
(Eq. (33)). Then for every outcome string there are a Pauli correction `X_a Z_b` on `D`,
eigenvalues `λ_i` and a scalar `c` such that, for every `s_D`, the corrected post-measurement state
of `D` is `c |s̄_D⟩` if `s̄_D` lies in the joint eigenspace of the logical operators
`Z̄^D_{φ_*([c_i])}` with eigenvalues `(-1)^{λ_i}`, and `0` otherwise: the circuit implements the
logical measurement `∏_{[c] ∈ B(H^{-1}(C))} M̄^D_{φ_*([c]), Z}` (Eq. (34)). (The measured qubits of
`C` are left in the product of the measured eigenstates by the measurement model.) -/
theorem theorem_III_8 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (φ : (chainMapComplex C D).ι → ZMod 2) (hφ : φ ∈ (chainMapComplex C D).cycles (-1))
    (cb : CohomBasis C (-1)) (LD : LogicalBasis D)
    (ψa : State (ClusterQ C)) (hψa : ψa ∈ clusterSpace C) :
    ∀ (mX : Cfg (C.BasisAt (-1))) (mZ : Cfg C.Qubit),
      ∃ (a b : D.Qubit → ZMod 2) (lam : Fin cb.k → ZMod 2) (c : ℂ),
        ∀ sD : Fin LD.k → ZMod 2,
          pauliOp a b *ᵥ measureAncZ mZ (measureAncX mX
              (surgeryCZ C D φ *ᵥ surgInit ψa (logState LD sD))) =
            (if ∀ i, ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) = lam i then c
              else 0) • logState LD sD := by sorry

end ChainMapHierarchy
