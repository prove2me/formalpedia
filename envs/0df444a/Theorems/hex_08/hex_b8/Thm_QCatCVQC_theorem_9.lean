-- Prove2me | Theorems.hex_08.hex_b8.Thm_QCatCVQC_theorem_9
-- name    : QCatCVQC.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:28.40591+00:00
-- url     : https://prove2.me/theorems/08b8c000-7c26-581c-82b9-9e664f74a20d
-- title:
--   Theorem 9 — Construction 2 is a witness-preserving argument for NP
-- statement:
--   Construction 2 (the 3-coloring protocol with coherent commitments $y_i=f_{pp}(\pi(w_i);r_i)$, a random edge challenge, opening, trapdoor release and recovery) is a witness-preserving argument for NP with soundness $1-\frac1{|E|}+\mathrm{negl}(\lambda)$, assuming a dual-mode trapdoor function family with state recovery. With the family of Theorem 7 (parameters chosen in the proof) it is $(1-2^{-\lambda})$-witness-preserving under the LWE assumption. Sufficiently many parallel repetitions give an argument of knowledge.
--
--   Formally: (1) for every family with two-bit inputs satisfying Definition 10, Construction 2's verifier with some efficient honest prover is a witness-preserving argument for 3-coloring with negligible $\mu_1,\mu_2$ and soundness $1-1/|E|$ up to a negligible term; (2) under LWE some family, run at a polynomial security-parameter schedule $\lambda'\ge\lambda$, makes it $(1-2^{-\lambda})$-witness-preserving; (3) for every such family a polynomial number $k$ of parallel copies is an argument of knowledge; (4) under LWE, with the family's parameters rescaled for the number of repetitions (the paragraph on quantitative preservation under repetition, p. 33), some polynomial number $k$ of fresh-key parallel copies is a $(1-2^{-\lambda})$-witness-preserving argument with negligible soundness and an argument of knowledge.
--
--   Differences from the source:
--   - reading: Construction 2 (its honest prover and verifier) → the verifier of Construction 2 exactly; existence of an efficient honest prover for it; reason: Construction 2's honest prover uses implementation subroutines (reversible circuits for PPT predicates, state preparations) fixed only up to approximation; the verifier, which carries soundness, is defined exactly
--   - reading: post-quantum LWE with superpolynomial modulus-to-noise ratio → UnderLWE: for every sufficiently large c₀, decisional LWE with n = κ², m = ⌈c₀ n log₂ q⌉, σ = n is hard for every choice of primes 2^{8κ} ≤ q < 2^{8κ+1}; reason: the assumption of Section 4.1 (p. 26), which is the one the paper invokes
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: 'the construction of Theorem 7, with parameters chosen below' → some family F satisfying Definition 10 run at a polynomial security parameter λ' ≥ λ depending on (λ, |x|); reason: the proof (p. 33) chooses κ from λ and the graph size
--   - reading: sufficiently many parallel repetitions → some polynomial k(λ, |x|) of parallel copies; reason: the proof takes k ≥ |E|λ
--   - generalization: parallel repetitions give an argument of knowledge → the k-fold protocol is an argument of knowledge and still witness-preserving with negligible soundness; reason: Lemma 3 composes the preservation; Theorem 16 uses both properties
--   - encoding: a random edge (i, j) ← E → the edge with index (λ+|x| coins) mod |E|; reason: statistical bias at most 2^{−λ}, absorbed in negl
--   - encoding: graphs x = (V, E) with E ⊆ V × V → instances are encoded strings (vertex count, edge list); Construction 2's verifier also rejects a challenged edge with an endpoint outside V; reason: an encoded edge list may name indices outside V; such strings are not graphs of the paper and are NO instances of the formal relation; on graphs the check never fires
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 31 (PDF 34), Theorem 9; pp. 31-33 (PDF 34-36), proof

import Mathlib
import Definitions.hex_e6.hex_98.Def_QCatCVQC_NP_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 9** (arXiv:2602.09282v2, p. 31, PDF 34). Construction 2 is a witness-preserving argument
for NP (3-coloring) with soundness `1 − 1/|E| + negl(λ)`, assuming a dual-mode trapdoor function
family with state recovery. With the family of Theorem 7 (parameters chosen as in the proof) it is
`(1 − 2^{−λ})`-witness-preserving under the LWE assumption. Sufficiently many parallel repetitions give
an argument of knowledge.

Formalized for the verifier of Construction 2 (`c2Verifier`, `k` parallel copies) and an honest
prover: (1) for every family `F` with two-bit inputs satisfying Definition 10, some efficient honest
prover makes Construction 2 a witness-preserving argument with negligible `μ₁, μ₂` and soundness
`1 − 1/|E|` (+ negl); (2) under LWE there is such a family, run at a security parameter `lp(λ, |x|)`,
making it `(1 − 2^{−λ})`-witness-preserving; (3) for every such family some polynomial number `k` of
parallel copies is an argument of knowledge (and still witness-preserving with negligible soundness);
(4) under LWE, with the family's parameter rescaled for the number of repetitions ("Quantitative
preservation under repetition", p. 33, PDF 36), some polynomial number `k` of fresh-key parallel copies
is a `(1 − 2^{−λ})`-witness-preserving argument with negligible soundness and an argument of
knowledge. -/
theorem theorem_9 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) :
    (∀ F : DMTF G, F.N = (fun _ => 2) → F.IsDMTF →
      ∃ P2 : (l : ℕ) → (x : Str) → Strategy G ((c2Verifier F (fun l _ => l) (fun _ _ => 1)).sh l x),
      ∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧
        IsWPA ⟨c2Verifier F (fun l _ => l) (fun _ _ => 1), P2, fun _ x => 2 * x.length, fun _ _ => 0⟩
          threeCol μ₁ μ₂ (fun _ x => 1 - 1 / (numEdges x : ℝ))) ∧
    UnderLWE G (∃ F : DMTF G, F.N = (fun _ => 2) ∧ F.IsDMTF ∧
      ∃ lp : ℕ → ℕ → ℕ, PolyBounded2 lp ∧ (∀ l n, l ≤ lp l n) ∧
      ∃ P2 : (l : ℕ) → (x : Str) → Strategy G ((c2Verifier F lp (fun _ _ => 1)).sh l x),
      ∃ μ₂ : ℕ → ℝ,
        IsWPA ⟨c2Verifier F lp (fun _ _ => 1), P2, fun _ x => 2 * x.length, fun _ _ => 0⟩
          threeCol (fun l => 1 / 2 ^ l) μ₂ (fun _ x => 1 - 1 / (numEdges x : ℝ))) ∧
    (∀ F : DMTF G, F.N = (fun _ => 2) → F.IsDMTF →
      ∃ k : ℕ → ℕ → ℕ, PolyBounded2 k ∧
      ∃ P2 : (l : ℕ) → (x : Str) → Strategy G ((c2Verifier F (fun l _ => l) k).sh l x),
      ∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧
        IsWPA ⟨c2Verifier F (fun l _ => l) k, P2, fun _ x => 2 * x.length, fun _ _ => 0⟩
          threeCol μ₁ μ₂ (fun _ _ => 0) ∧
        IsNPAoK (G := G) (c2Verifier F (fun l _ => l) k) threeCol (fun _ => 0)) ∧
    UnderLWE G (∃ F : DMTF G, F.N = (fun _ => 2) ∧ F.IsDMTF ∧
      ∃ lp k : ℕ → ℕ → ℕ, PolyBounded2 lp ∧ PolyBounded2 k ∧ (∀ l n, l ≤ lp l n) ∧
      ∃ P2 : (l : ℕ) → (x : Str) → Strategy G ((c2Verifier F lp k).sh l x),
      ∃ μ₂ : ℕ → ℝ,
        IsWPA ⟨c2Verifier F lp k, P2, fun _ x => 2 * x.length, fun _ _ => 0⟩
          threeCol (fun l => 1 / 2 ^ l) μ₂ (fun _ _ => 0) ∧
        IsNPAoK (G := G) (c2Verifier F lp k) threeCol (fun _ => 0)) := by sorry

end QCatCVQC
