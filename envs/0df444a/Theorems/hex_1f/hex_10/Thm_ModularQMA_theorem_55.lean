-- Prove2me | Theorems.hex_1f.hex_10.Thm_ModularQMA_theorem_55
-- name    : ModularQMA.theorem_55
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:54.852831+00:00
-- url     : https://prove2.me/theorems/1f103605-e3f9-5163-844e-95b7e32d1f60
-- title:
--   Theorem 55 (main result): succinct classically-verifiable (1 − negl, negl) arguments for QMA from OSP and collapsing hashes (corrected: completeness on instances polynomially related to λ)
-- statement:
--   Assuming OSP and collapsing hash functions, there is a fixed polynomial $p$ such that every QMA promise problem $L$ (with any QMA verifier family for $L$) has a succinct classically-verifiable $(1-\mathrm{negl}(\lambda),\mathrm{negl}(\lambda))$ argument (Definition 5): a PPT verifier family $V(1^\lambda,x)$ such that some QPT honest prover with a suitable input state is accepted with probability $\ge1-\mathrm{negl}(\lambda)$ on every yes-instance whose length is polynomially related to $\lambda$; every non-uniform QPT prover is accepted with probability $\le\mathrm{negl}(\lambda)$ on every polynomial-length sequence of no-instances; and for all large $\lambda$, on instances with $|x|\le q(\lambda)$, the communication is at most $p(\lambda)$ and the verifier's running time at most $(|x|+1)p(\lambda)$.
--
--   Differences from the source:
--   - correction: completeness for every x ∈ L_yes (Definition 5, x fixed while λ grows) → completeness uniformly over x ∈ L_yes with |x| ≤ q(λ) and λ ≤ q(|x|), for every polynomial q (one negligible function per q); reason: p. 51: "|x| is always polynomially-related to the security parameter λ"; Lemma 37 gives a gap 1 − negl(|x|), so for a fixed x the honest acceptance probability is 1 − Θ(α(|x|)) − negl(λ), not 1 − negl(λ); excluded: instances whose length is not polynomially related to λ
--   - reading: an argument system for QMA (Definition 5: for any L in QMA) → for every promise problem L with a QMA verifier family V_q (published QMA, 2/3 vs 1/3), a verifier family for L; the polynomials of the statement are fixed before L; reason: the verifier receives L's verifier C as part of its input (Protocol 7); with C fixed per L this is one protocol per L
--   - reading: a QPT prover P(1^λ, |ψ⟩, x) and "there exists a state |ψ⟩" → an honest prover of size poly(λ + |x|) whose private register starts as ψ ⊗ |0…0⟩ for an arbitrary density matrix ψ on polynomially many qubits; reason: Definition 5 lets the state be any state (e.g. several witness copies)
--   - reading: soundness for any x ∈ L_no and any QPT adversary → for every sequence of no-instances of polynomially bounded length and every non-uniform QPT prover, acceptance ≤ β(λ) + μ(λ), μ negligible and depending on the prover; reason: negligible terms depend on the adversary (Definition 4); fixed instances are the constant sequences
--   - reading: succinct: total communication ≤ p(λ), V's run-time ≤ |x|·p(λ) → for every polynomial q and all λ ≥ λ₀(q), on instances with |x| ≤ q(λ): communication ≤ p(λ) and the canonical verifier, run by one multi-stack machine, takes time ≤ (|x| + 1)·p(λ); reason: instances are polynomially related to λ (p. 51); the round count of Protocol 7 is poly(λ, log |x|); the + 1 only matters at |x| = 0
--   - reading: assuming OSP (Definition 12) → an OSP protocol exists: PPT sender, QPT receiver, correctness as the expected squared norm E‖Π_b|s⟩|ψ⟩‖² = 1 − negl(λ), security against every QPT receiver with a final QPT measurement; reason: for t ∈ [0,1], 1 − t ≤ 1 − t² ≤ 2(1 − t), so the squared and unsquared expectations are equivalent
--   - reading: assuming collapsing hash functions → an efficient compressing (ℓ(λ) > λ) hash family satisfying Definition 8 exists; reason: Definition 8 for a family that is not compressing is trivial
--   - correction: Definition 8: the adversary sends y ∈ {0,1}^{ℓ(λ)} and a λ-qubit register X → y ∈ {0,1}^λ and X of ℓ(λ) qubits; reason: h maps ℓ(λ)-bit inputs to λ-bit outputs (p. 10), and the challenger compares h(X) with y; the lengths are swapped in the text (typo)
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Theorem 55, p. 51

import Mathlib
import Definitions.hex_e8.hex_99.Def_ModularQMA_Arguments

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Theorem 55** (p. 51, main result). Assuming OSP and collapsing hash functions, there is a
fixed polynomial `p` such that every QMA promise problem `L` (with any QMA verifier family for
`L`) has a succinct classically-verifiable `(1 − negl(λ), negl(λ))` argument (Definition 5): a
PPT verifier, completeness `1 − negl(λ)`, soundness error `negl(λ)` against non-uniform QPT
provers, communication `≤ p(λ)` and verifier run-time `≤ (|x| + 1)·p(λ)`. -/
theorem theorem_55 : OSPExists → CollapsingHashExists →
    ∃ p : Polynomial ℕ, ∀ (L : PromiseProblem) (Vq : Str → Verifier gatesHP),
      IsQMAVerifierFor L Vq →
      ∃ V : ℕ → Str → CVer, IsClassicalArgument V L (fun _ => 0) ∧ Succinct V p := by sorry

end ModularQMA
