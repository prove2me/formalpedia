-- Prove2me | Theorems.hex_44.hex_0c.Thm_TransducerLCU_lemma_3_1
-- name    : TransducerLCU.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:00.815797+00:00
-- url     : https://prove2.me/theorems/440cbf1b-f655-5c36-a497-37c0d6cc3ebd
-- title:
--   Lemma 3.1 (transducer for unitary composition; corrected: $\|E(I-T)^{-1}\|=\sqrt L$ for $H\ne\{0\}$) — clock transducer $[0,E;B,T]$, $T^L=0$, one select call, $K(S)\le L$, $\|E(I-T)^{-1}\|=\sqrt L$
-- statement:
--   Let $L\ge1$ and let $G_0,\dots,G_L$ be oracle-independent unitaries on a finite-dimensional space $H$. There are unitaries $W_0,W_1$ on $H\oplus(\mathbb C^L\otimes H)$, depending only on the $G_k$, with the following property. For every choice of oracle unitaries $O_0,\dots,O_{L-1}$ on $H$, the clock transducer $S=[D,E;B,T]$ of Eq. (33) satisfies:
--   * $S=W_1\big(I\oplus\sum_{k=0}^{L-1}|k\rangle\langle k|\otimes O_k\big)W_0$, i.e. one call to the select oracle;
--   * $S$ is a transducer of $V=G_LO_{L-1}G_{L-1}\cdots G_1O_0G_0$;
--   * $D=0$ and $T^L=0$, so $I-T$ is invertible;
--   * $V=E(I-T)^{-1}B$, $K(S)=\|(I-T)^{-1}\|\le L$, $\|(I-T)^{-1}B\psi\|^2=L\|\psi\|^2$ for every $\psi$, and, when $H\ne\{0\}$, $\|E(I-T)^{-1}\|=\sqrt L$.
--
--   Differences from the source:
--   - correction: ‖E(I − T)⁻¹‖ = √L on a finite-dimensional space H (any dimension) → Nonempty H → ‖E(I − T)⁻¹‖ = √L (every other clause on the full domain); reason: for H = {0} every operator is the empty matrix, so ‖E(I − T)⁻¹‖ = 0 ≠ √L; the proof's (44) uses that each R_k is unitary on a nonzero space (R_k R_k† = I has norm 1). Excluded cases: the last identity for the zero-dimensional register only (a qubit register has 2^n ≥ 1 states)
--   - generalization: there exists a transducer S with action V having properties 1-3 → the explicit clock transducer of Eq. (33) (the proof's construction) has every property; reason: naming the construction implies the existential; it is the S of the proof (p. 16)
--   - reading: 'each implementation of S requires one call to the select oracle Σ_k |k⟩⟨k| ⊗ O_k' → ∃ unitaries W₀, W₁ depending only on L and the G_k, quantified before the O_k, with S = W₁ (I ⊕ Σ_k |k⟩⟨k| ⊗ O_k) W₀ for every choice of the O_k; reason: factorization (41); without uniformity in the oracles the clause has no content (pitfall: S could be chosen after V)
--   - encoding: O_k 'represent one oracle call' → arbitrary unitaries O_k on H (hypothesis: each O_k unitary); reason: an oracle call is a unitary on the circuit's register; S is unitary only then
--   - encoding: L oracle calls (L implicit) → hypothesis 1 ≤ L; reason: the lemma is about a circuit with oracle calls (the select oracle Σ_{k=0}^{L−1} is empty for L = 0, and the form [0, E; B, T] with T^L = 0 needs a clock); planning boundary convention
--   - encoding: finite-dimensional Hilbert spaces / qubit registers, operators, spectral norm → coordinate spaces over finite index types (any dimension), complex matrices, the L2 operator norm (Matrix.Norms.L2Operator); reason: Lean convention; same instances (s qubits is the index type Fin (2^s))
-- source:
--   arXiv:2609.40073v1, Lemma 3.1, p. 15

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_65.hex_74.Def_TransducerLCU_ClockTransducer

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Lemma 3.1** (Transducer for unitary composition; arXiv:2609.40073v1, p. 15, construction
Eqs. (33), (39)–(41), p. 16). Let `L ≥ 1` and let `G_0, …, G_L` be oracle-independent unitaries on a
finite-dimensional `H` (corrected: the last identity `‖E (I − T)⁻¹‖ = √L` is stated for `H ≠ {0}`
only; for `H = {0}` one has `‖E (I − T)⁻¹‖ = 0 ≠ √L`).
There are oracle-independent unitaries `W_0, W_1` (depending only on the
`G_k`) such that for every choice of oracle unitaries `O_0, …, O_{L−1}` on `H`, the clock transducer
`S = [D, E; B, T]` of Eq. (33), on `H ⊕ (ℂ^L ⊗ H)`:
* is implemented with one call to the select oracle: `S = W_1 (I ⊕ Σ_k |k⟩⟨k| ⊗ O_k) W_0`;
* is a transducer of `V = G_L O_{L−1} G_{L−1} ⋯ G_1 O_0 G_0`;
* has the form `D = 0`, `T^L = 0` (so `I − T` is invertible);
* satisfies `V = E (I − T)⁻¹ B`, `K(S) = ‖(I − T)⁻¹‖ ≤ L`, `‖(I − T)⁻¹ B ψ‖² = L ‖ψ‖²` for every `ψ`,
  and, when `H ≠ {0}`, `‖E (I − T)⁻¹‖ = √L`. -/
theorem lemma_3_1 {H : Type} [Fintype H] [DecidableEq H] (L : ℕ) (hL : 1 ≤ L)
    (G : Fin (L + 1) → Matrix H H ℂ) (hG : ∀ k, G k ∈ Matrix.unitaryGroup H ℂ) :
    ∃ W₀ W₁ : Matrix (H ⊕ (Fin L × H)) (H ⊕ (Fin L × H)) ℂ,
      W₀ ∈ Matrix.unitaryGroup (H ⊕ (Fin L × H)) ℂ ∧
      W₁ ∈ Matrix.unitaryGroup (H ⊕ (Fin L × H)) ℂ ∧
      ∀ O : Fin L → Matrix H H ℂ, (∀ k, O k ∈ Matrix.unitaryGroup H ℂ) →
        clockTransducer G O = W₁ * Matrix.fromBlocks 1 0 0 (selectOp O) * W₀ ∧
        (∃ Γ : Matrix (Fin L × H) H ℂ, IsTransducer (clockTransducer G O) (circuitProd G O) Γ) ∧
        dBlock (clockTransducer G O) = 0 ∧
        tBlock (clockTransducer G O) ^ L = 0 ∧
        IsUnit (1 - tBlock (clockTransducer G O)) ∧
        circuitProd G O = eBlock (clockTransducer G O) *
          (1 - tBlock (clockTransducer G O))⁻¹ * bBlock (clockTransducer G O) ∧
        resolventNorm (clockTransducer G O) ≤ L ∧
        (∀ ψ : H → ℂ, vnorm (((1 - tBlock (clockTransducer G O))⁻¹ *
            bBlock (clockTransducer G O)) *ᵥ ψ) ^ 2 = L * vnorm ψ ^ 2) ∧
        (Nonempty H → ‖eBlock (clockTransducer G O) * (1 - tBlock (clockTransducer G O))⁻¹‖ =
          Real.sqrt L) := by sorry

end TransducerLCU
