-- Prove2me | Theorems.hex_30.hex_88.Thm_AdvFTQC_CodeSwitching_lemma_5_14
-- name    : AdvFTQC.CodeSwitching.lemma_5_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:13.400765+00:00
-- url     : https://prove2.me/theorems/30883b81-733b-537f-a51c-309837ae4213
-- title:
--   Lemma 5.14 — transversal $CX^a$ is a fault-tolerant gadget on two copies of a CSS subsystem code, $\lambda_{\rm out}=2\lambda_{\rm in}+\lambda_{\rm run}$
-- statement:
--   Let $C=(C_X,C_Z)$ be an $[[n,k]]_q$ CSS subsystem code with CSS encoding map $\mathrm{Enc}$. For $\lambda_{\rm in},\lambda_{\rm run}\ge0$ let $\lambda_{\rm out}=2\lambda_{\rm in}+\lambda_{\rm run}$, $D_{\rm in}=(C,\mathrm{Enc},\{|0^{k'}\rangle\langle0^{k'}|\},2^{[n]}|_{\ge\lambda_{\rm in}})$ and $D_{\rm out}=(C,\mathrm{Enc},\{|0^{k'}\rangle\langle0^{k'}|\},2^{[n]}|_{\ge\lambda_{\rm out}})$. Then for every $a\in\mathbb F_q$ there is a quantum circuit $\mathcal Q$ using gate set $\{CX^a\}$, space $|N|=2n$ and time $T=1$ such that $(\mathcal Q,2^{[n]\sqcup2}|_{\ge\lambda_{\rm run}},D_{\rm in}^{\sqcup2},D_{\rm out}^{\sqcup2})$ is a fault-tolerant gadget for the channel $\bar{\mathcal O}$ on $[k]\sqcup[k]$ that applies the unitary $(CX^a)^{\otimes k}$.
--
--   **Formalization Note** $D^{\sqcup2}$ is `unionCode` over `Fin 2` (Definition 3.26), on the qudits `Σ _ : Fin 2, V`. $(CX^a)^{\otimes k}$ is `transversalCX a`: logical qudit $j$ of the first copy controls logical qudit $j$ of the second.
--
--   Differences from the source:
--   - reading: (CX^a)^{⊗k} on [k]^{⊔2} → control the j-th logical qudit of the first copy, target the j-th of the second, for every j; reason: the proof (p. 59) maps |x_1⟩|x_2⟩ to |x_1⟩|a x_1 + x_2⟩
--   - encoding: [n]^{⊔2}, [k]^{⊔2}, D^{⊔2} → sigma types Σ _ : Fin 2, V (resp. K); unionCode over Fin 2; reason: Definition 3.26 with sigma types
--   - encoding: [[n, k]]_q code on the qudits [n], logical qudits [k], gauge qudits [k′] → finite types V, K, K′ (n = |V|, k = |K|, k′ = |K′|); the encoding map as a linear lift (EncodedCode); reason: Lean convention; every [[n, k]] code is an instance with V = Fin n, and conversely
--   - reading: Q uses gate set {CX^a}: each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet: each step is a product of gates of {CX^a} on pairwise disjoint qudits, qudits not acted on are idle, and CF postselection blocks (if any) partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits leave qudits idle (as in mission III)
--   - encoding: a quantum circuit Q using space N and time T → existential finite qudit type N', time T : ℕ, postselection coordinates M and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
--   - encoding: E_run = 2^{[n]}|_{≥λ_run} (time T = 1) → badPow (atLeast (allSubsets N') λ_run) T together with T = 1; reason: 2^{N}|^{⊔T}_{≥λ} on N × [T] with T = 1 is 2^{N}|_{≥λ}; no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.14, p. 58

import Mathlib
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps
import Definitions.hex_54.hex_47.Def_AdvFTQC_CodeSwitching_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.14** (transversal `CX`; arXiv:2608.16857v2, p. 58). Let `C = (C_X, C_Z)` be an
`[[n, k]]_q` CSS subsystem code on the qudits `V` (logical register `K`, gauge register `K'`) with
CSS encoding map `Enc`. For `λ_in, λ_run ≥ 0` let `λ_out = 2λ_in + λ_run`, and
`D_in = (C, Enc, {|0^{k'}⟩⟨0^{k'}|}, 2^{[n]}|_{≥λ_in})`,
`D_out = (C, Enc, {|0^{k'}⟩⟨0^{k'}|}, 2^{[n]}|_{≥λ_out})`. Then for every `a ∈ F_q` there is a
quantum circuit `Q` using gate set `{CX^a}`, space `|N| = 2n` and time `T = 1` such that
`(Q, 2^{[n]⊔2}|_{≥λ_run}, D_in^{⊔2}, D_out^{⊔2})` is a fault-tolerant gadget for the channel on
`[k] ⊔ [k]` that applies the unitary `(CX^a)^{⊗k}` (control in the first copy, target in the
second). -/
theorem lemma_5_14 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K']
    (D : EncodedCode F V K K') (hD : D.IsCSSEncoding)
    (lamIn lamRun : ℝ) (hIn : 0 ≤ lamIn) (hRun : 0 ≤ lamRun) (a : F) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' (Σ _ : Fin 2, V) (Σ _ : Fin 2, V) M T),
      Q.UsesGateSet (IsCXGateOf a) ∧ Fintype.card N' = 2 * Fintype.card V ∧ T = 1 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (unionCode fun _ : Fin 2 =>
          (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
            DecoratedCode F V K K'))
        (unionCode fun _ : Fin 2 =>
          (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) (2 * lamIn + lamRun)⟩ :
            DecoratedCode F V K K'))
        {transversalCX a} := by sorry

end AdvFTQC.CodeSwitching
