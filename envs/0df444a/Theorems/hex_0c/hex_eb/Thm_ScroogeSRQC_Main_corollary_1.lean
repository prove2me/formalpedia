-- Prove2me | Theorems.hex_0c.hex_eb.Thm_ScroogeSRQC_Main_corollary_1
-- name    : ScroogeSRQC.Main.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:24.02562+00:00
-- url     : https://prove2.me/theorems/0ceb97a2-4cc2-5316-acfa-37c8b5e91503
-- title:
--   Corollary 1 (corrected: $S^Z_{\rho_A}\subseteq S^Z_{\psi'_A}$ almost surely) — $\Pr(S^Z_{\psi'_A}=S^Z_{\rho_A})\ge1-\varepsilon-(1+\varepsilon)2^{-(n_B-k_B)}$
-- statement:
--   **Corollary 1.** Let $[n]=A\sqcup B$, let $\rho_A$ and $\rho_B$ be mixed stabilizer states on $A$ and $B$, where $\rho_B$ has $2^{k_B}$ stabilizers and $n_B=|B|$, and let $\rho=\rho_A\otimes\rho_B$. Write $S^Z_{\rho_A}$ for the Z-type stabilizer subgroup of $\rho$ local on $A$. Let $\varepsilon\ge0$ and let $\mathcal D'_\rho$ be a distribution of $n$-qubit pure states such that almost surely every Z-type stabilizer of $\rho$ local on $A$ stabilizes $|\psi'\rangle$ ($S^Z_{\rho_A}\subseteq S^Z_{\psi'_A}$; this holds, e.g., when $\mathcal D'_\rho$ is supported in the range of $\rho$), and that satisfies Eq. (C21) with the single observable
--   $$O=2^{n_A}\sum_{x\in\{0,1\}^{n_A}}|x\rangle\langle x|\otimes I^{\otimes n_B}\otimes|x\rangle\langle x|\otimes I^{\otimes n_B}.\tag{C22}$$
--   For $|\psi'\rangle\sim\mathcal D'_\rho$ let $S^Z_{\psi'_A}$ be its Z-type stabilizer subgroup local on $A$. Then
--   $$\Pr_{|\psi'\rangle\sim\mathcal D'_\rho}\big(S^Z_{\psi'_A}=S^Z_{\rho_A}\big)\ge1-\varepsilon-\frac{1+\varepsilon}{2^{n_B-k_B}}.\tag{C23}$$
--
--   The corollary extends Lemma 4 to approximate Scrooge 2-designs; in Appendix C 3 it is applied to post-measurement ensembles of Clifford circuits, whose states lie in the support of their background state.
--
--   Differences from the source:
--   - correction: any distribution D'_ρ of pure states satisfying (C21) for the observable (C22) → additionally, S^Z_{ρ_A} ⊆ S^Z_{ψ'_A} for D'_ρ-almost every state ψ'; reason: false as printed: for ρ_A = |0⟩⟨0|, ρ_B = I/2 (n_A = n_B = 1, k_B = 0) and D' the point mass at |1⟩|0⟩, both sides of (C21) for (C22) equal 2, so ε = 0 is admissible, but S^Z_{ψ'_A} = {I, −Z_A} ≠ {I, Z_A} = S^Z_{ρ_A} and the probability is 0 < 1/2; the proof's last step (C28), through (C19), needs S^Z_{ρ_A} ⊆ S^Z_{ψ'_A} (then a strictly larger group has at least twice the order), and with it the proof goes through, since 2^{n_A}Σ_x p_A(x)² ≥ |S^Z_{ψ'_A}| for every pure state; the inclusion holds for every state in the range of ρ (the paper's application on PDF p. 45); excluded cases: distributions giving positive mass to states that some Z-type stabilizer of ρ local on A does not stabilize. See DISPROOF.md
--   - encoding: a distribution of n-qubit pure states → a probability measure on state vectors, almost surely of unit norm; reason: the event and (C21) depend only on the state up to phase
--   - encoding: [n] = A ⊔ B, ρ_A, ρ_B from the setting of Lemma 4 (PDF p. 35) → registers QA ⊕ QB, ρ_A and ρ_B mixed stabilizer states, n_B = k_B + l_B, ε ≥ 0 (Definition 4); reason: the corollary's setting is that of Lemma 4 and Definition 4
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF p. 36, Corollary 1, Eqs. (C21)–(C23)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_17.hex_42.Def_ScroogeSRQC_Main_StabProduct

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory

/-- **Corollary 1** (arXiv:2608.12255v1, Appendix C 1, PDF p. 36, Eq. (C23); corrected: every
Z-type stabilizer of `ρ` local on `A` stabilizes `D'_ρ`-almost every state). Let
`ρ = ρ_A ⊗ ρ_B` be a product of mixed stabilizer states, `ρ_B` with `2^{k_B}` stabilizers and
`n_B = k_B + l_B` qubits, let `ε ≥ 0`, and let `D'_ρ` be a distribution of pure states with
`S^Z_{ρ_A} ⊆ S^Z_{ψ'_A}` almost surely (true, e.g., when `D'_ρ` is supported in the range of `ρ`),
satisfying Eq. (C21) with the observable (C22). Then
`Pr_{|ψ'⟩∼D'_ρ}(S^Z_{ψ'_A} = S^Z_{ρ_A}) ≥ 1 - ε - (1 + ε)/2^{n_B - k_B}`. -/
theorem corollary_1 {QA QB : Type} [Fintype QA] [DecidableEq QA] [Fintype QB] [DecidableEq QB]
    (ρA : Matrix (QA → Bool) (QA → Bool) ℂ) (ρB : Matrix (QB → Bool) (QB → Bool) ℂ)
    (hA : IsMixedStab ρA) (hB : IsMixedStab ρB) (kB lB : ℕ)
    (hkB : (stabOf ρB).ncard = 2 ^ kB) (hnB : Fintype.card QB = kB + lB)
    (μ : Measure (EuclideanSpace ℂ ((QA ⊕ QB) → Bool))) [IsProbabilityMeasure μ]
    (hunit : ∀ᵐ ψ ∂μ, normSq (fun x => ψ x) = 1)
    (hincl : ∀ᵐ ψ ∂μ, zStabLocalOf (tensorOp ρA ρB) (leftPart QA QB) ⊆
          zStabLocal (fun x => ψ x) (leftPart QA QB))
    (ε : ℝ) (hε : 0 ≤ ε) (hC21 : SatisfiesC21 ε (tensorOp ρA ρB) μ (obsC22 QA QB)) :
    1 - ε - (1 + ε) / (2 : ℝ) ^ lB ≤
      (μ {ψ | zStabLocal (fun x => ψ x) (leftPart QA QB) =
        zStabLocalOf (tensorOp ρA ρB) (leftPart QA QB)}).toReal := by sorry

end ScroogeSRQC.Main
