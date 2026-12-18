-- Prove2me | Theorems.hex_3c.hex_dc.Thm_TransducerLCU_corollary_3_3
-- name    : TransducerLCU.corollary_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:03.825097+00:00
-- url     : https://prove2.me/theorems/3cdc3e16-608c-5093-b066-21e34697950a
-- title:
--   Corollary 3.3 (transducer for transducer and unitary composition) — gates, inverses, $\otimes I$, controls: the $w$ and $K$ bounds of Lemma 3.2, one select call
-- statement:
--   Let $L\ge1$. For $1\le j\le L$ let $V_j$ act on $H_j$ (dimensions may differ), and let $S_j=[D_j,E_j;B_j,T_j]$ on $H_j\oplus K_j$ be a transducer of $V_j$ with catalyst map $\Gamma_j$ and $I-T_j$ invertible.
--
--   Each $\tilde V_j$ acts on a common space $X$ and is a fixed variant of $V_j$. Identify $X$ with $H_j\otimes\mathbb C^{n_j}$ by a fixed relabelling of basis states; then $\tilde V_j=\sum_z|z\rangle\langle z|\otimes M_z$ with $M_z=V_j$ or $V_j^\dagger$ when a fixed predicate $\mathrm{ctrl}_j(z)$ holds and $M_z=I$ otherwise. This covers $V_j$, $V_j\otimes I$, their inverses and controlled versions. Let $G_0,\dots,G_L$ be unitaries on $X$ independent of the $V_j$.
--
--   There are fixed data, depending only on $L$, the spaces, the variants and the $G_k$: a private space, an idle register, a relabelling of basis states and unitaries $W_0,W_1$. For all such $V_j$, $S_j$, $\Gamma_j$, let $S=W_1\big((\bigoplus_j\tilde S_j)\oplus I\big)W_0$. This is one query to the select oracle of the $S_j$, each in the matching variant $\tilde S_j=\sum_z|z\rangle\langle z|\otimes(S_j\text{ or }S_j^\dagger\text{ if }\mathrm{ctrl}_j(z)\text{ else }I)$. Then $S$ has $I-T$ invertible and is a transducer of $G_L\tilde V_LG_{L-1}\tilde V_{L-1}\cdots G_1\tilde V_1G_0$ with a catalyst map $\Gamma$ such that
--   $$w(S)\le L-1+\sum_{j=1}^Lw(S_j)\quad(84),\qquad K(S)\le\max_jK(S_j)+(L-1)\big(1+\max_jw(S_j)\big)\quad(85).$$
--
--   Differences from the source:
--   - generalization: Ṽ_j is one of: V_j, V_j ⊗ I, their inverses and controlled versions → Ṽ_j = Σ_z |z⟩⟨z| ⊗ (V_j or V_j† if ctrl_j z else I) after a fixed basis relabelling e_j : X ≃ H_j × Fin n_j, for any predicate ctrl_j; reason: ctrl ≡ true gives V_j ⊗ I (and V_j for n_j = 1), ctrl z = (z = 1) gives controlled-V_j, adj gives inverses; other predicates (multi-controlled) are extra cases
--   - reading: 'using one query to the select oracle of S_j' → S = W₁ ((⊕_j S̃_j ⊕ I) relabelled by a fixed bijection) W₀ with S̃_j the matching variant of S_j and unitaries W₀, W₁ fixed before the V_j, S_j; reason: the discussion on p. 20 builds S from the variants of the S_j and V_j-independent gates; uniformity makes the clause non-trivial
--   - encoding: K(S_j) (invertibility of I − T_j implicit); K(S) for the composite → hypothesis IsUnit (1 − T_j) for every j; IsUnit (1 − T) is part of the conclusion; reason: K is only defined for invertible I − T (Eq. (14))
--   - encoding: V_j unitaries → unitarity not assumed; reason: follows from the transducer property with I − T_j invertible (Lemma 2.7(1)); no instance changes
--   - encoding: 1 ≤ j ≤ L (L ≥ 1 implicit), max_j → hypothesis 1 ≤ L, Lean index j : Fin L; max_j as ⨆ over Fin L; reason: max over an empty index set is undefined
--   - encoding: finite-dimensional Hilbert spaces / qubit registers, operators, spectral norm → coordinate spaces over finite index types (any dimension), complex matrices, the L2 operator norm (Matrix.Norms.L2Operator); reason: Lean convention; same instances (s qubits is the index type Fin (2^s))
-- source:
--   arXiv:2609.40073v1, Corollary 3.3, p. 21

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Corollary 3.3** (Transducer for transducer and unitary composition; arXiv:2609.40073v1,
p. 21, discussion on p. 20). Let `L ≥ 1`. For `1 ≤ j ≤ L` (Lean index `j : Fin L`) let `V_j` act on
`H_j` (dimensions may differ) and let `S_j = [D_j, E_j; B_j, T_j]` on `H_j ⊕ K_j` be a transducer of
`V_j` with catalyst map `Γ_j` and `I − T_j` invertible. Each `Ṽ_j` acts on the common space `X` and is
a fixed variant of `V_j`: `X` is identified with `H_j ⊗ ℂ^{n_j}` by a fixed basis bijection `e_j`, and
`Ṽ_j = Σ_z |z⟩⟨z| ⊗ (V_j^{(†)} if ctrl_j z else I)` (`V_j`, `V_j ⊗ I`, their inverses and controlled
versions). Let `G_0, …, G_L` be unitaries on `X` independent of the `V_j`.

Then, with fixed data depending only on `L`, the spaces and the variants (a private space `ℂ^n`, an
idle register `ℂ^m`, a bijection of basis states, and unitaries `W_0, W_1`), for all such `S_j` the
operator `S = W_1 (⊕_j S̃_j ⊕ I) W_0` — one query to the select oracle of the `S_j`, each in the
matching variant `S̃_j = Σ_z |z⟩⟨z| ⊗ (S_j^{(†)} if ctrl_j z else I)` — is a transducer of
`G_L Ṽ_L G_{L−1} Ṽ_{L−1} ⋯ G_1 Ṽ_1 G_0` with `I − T` invertible, a catalyst map `Γ` with
`w(S) ≤ L − 1 + Σ_j w(S_j)` (84) and `K(S) ≤ max_j K(S_j) + (L − 1)(1 + max_j w(S_j))` (85). -/
theorem corollary_3_3 (L : ℕ) (hL : 1 ≤ L) {X : Type} [Fintype X] [DecidableEq X]
    (H K : Fin L → Type) [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
    [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)]
    (nz : Fin L → ℕ) (e : ∀ j, X ≃ H j × Fin (nz j)) (adj : Fin L → Bool)
    (ctrl : ∀ j, Fin (nz j) → Bool)
    (G : Fin (L + 1) → Matrix X X ℂ) (hG : ∀ k, G k ∈ Matrix.unitaryGroup X ℂ) :
    ∃ (n m : ℕ) (eS : X ⊕ Fin n ≃ (Σ j : Fin L, (H j ⊕ K j) × Fin (nz j)) ⊕ Fin m)
      (W₀ W₁ : Matrix (X ⊕ Fin n) (X ⊕ Fin n) ℂ),
      W₀ ∈ Matrix.unitaryGroup (X ⊕ Fin n) ℂ ∧ W₁ ∈ Matrix.unitaryGroup (X ⊕ Fin n) ℂ ∧
      ∀ (V : ∀ j, Matrix (H j) (H j) ℂ) (S : ∀ j, Matrix (H j ⊕ K j) (H j ⊕ K j) ℂ)
        (Γ : ∀ j, Matrix (K j) (H j) ℂ),
        (∀ j, IsTransducer (S j) (V j) (Γ j)) → (∀ j, IsUnit (1 - tBlock (S j))) →
        let Sc : Matrix (X ⊕ Fin n) (X ⊕ Fin n) ℂ :=
          W₁ * (Matrix.fromBlocks
            (Matrix.blockDiagonal' fun j => controlledCall (adj j) (ctrl j) (S j))
            0 0 (1 : Matrix (Fin m) (Fin m) ℂ)).submatrix eS eS * W₀
        IsUnit (1 - tBlock Sc) ∧
        ∃ Γc : Matrix (Fin n) X ℂ,
          IsTransducer Sc (circuitProd G fun j => callOp (e j) (adj j) (ctrl j) (V j)) Γc ∧
          wComplexity Γc ≤ (L - 1 : ℝ) + ∑ j, wComplexity (Γ j) ∧
          resolventNorm Sc ≤
            (⨆ j, resolventNorm (S j)) + (L - 1 : ℝ) * (1 + ⨆ j, wComplexity (Γ j)) := by sorry

end TransducerLCU
