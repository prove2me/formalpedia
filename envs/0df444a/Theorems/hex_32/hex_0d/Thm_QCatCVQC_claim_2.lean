-- Prove2me | Theorems.hex_32.hex_0d.Thm_QCatCVQC_claim_2
-- name    : QCatCVQC.claim_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:47.567949+00:00
-- url     : https://prove2.me/theorems/320d8d3d-b4ea-5b6b-88ee-d5ec60a15add
-- title:
--   Claim 2 — Construction 3 is gentle
-- statement:
--   Construction 3 is gentle (Definition 12) with respect to $(P,V)$: compiling a non-adaptive CVQC with a strict polynomial-time prover, the compiled honest execution (conditioned on the base coins $r$, averaged over the compiler's randomness) equals, up to negligible trace distance, the measurement $\{\Pi^{acc}_r,\Pi^{rej}_r\}$ of the coherent base execution on $|w,0^*\rangle$ together with the verdict, jointly with any untouched reference.
--
--   Formally, the verifier of Construction 3 built from the base verifier, a dual-mode trapdoor family and witness-preserving NP arguments has a strict polynomial-time honest prover that is gentle w.r.t. the base protocol.
--
--   Differences from the source:
--   - reading: Construction 3 (its honest prover and verifier) → the verifier of Construction 3 exactly; existence of an efficient honest prover for it; reason: Construction 3's honest prover uses implementation subroutines (reversible circuits for PPT predicates, state preparations) fixed only up to approximation; the verifier, which carries soundness, is defined exactly
--   - reading: a dual-mode trapdoor family with state recovery and a witness-preserving argument for NP → F satisfies Definition 10; W R is a witness-preserving argument for every NP relation R with negligible preservation error and negligible soundness; reason: 'argument for NP' read as one argument for every NP language
--   - encoding: f_pp evaluated on the answer a_i → a_i padded with zeros to F's input length N(λ), assumed ≥ the base answer length; reason: X = {0,1}^N must contain the message; padding changes no message
--   - encoding: the base verifier's internal state st → st = the base coins r; reason: V_1 is a deterministic function of the coins, so the coins determine V_2(st, ·)
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 39 (PDF 42), Claim 2

import Mathlib
import Definitions.hex_f1.hex_29.Def_QCatCVQC_Gentle_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 2** (Section 6.2.1, proof of Theorem 10; arXiv:2602.09282v2, p. 39, PDF 42).
Construction 3 is gentle (Definition 12) with respect to `(P, V)`.

Formalized for the verifier of Construction 3 built from the base non-adaptive verifier, a dual-mode
trapdoor family `F` (Definition 10) and witness-preserving arguments `W` for NP (Definition 11, with
negligible preservation error): some strict polynomial-time honest prover for it is gentle with respect
to the base protocol (instances `|x| ≤ q(λ)`). -/
theorem claim_2 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang) (Vq : QMAVerifier G) (a b : ℕ → ℝ)
    (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (F : DMTF G) (W : NPRel → Protocol G)
    (Pb : Protocol G) (hVb : VerifierPPT Pb.V) (hNA : NonAdaptive Pb.V) (hPb : ProverStrict Pb)
    (hin : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (hFN : ∀ l n, n ≤ q.eval l → (Pb.V.shape l n).alen ≤ F.N l)
    (hF : F.IsDMTF)
    (hW : ∀ R : NPRel, R.IsNP → ∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧ IsWPA (W R) R μ₁ μ₂ (fun _ _ => 0)) :
    let Rnd := ndRel Pb.V F (fun l _ => l)
    let V' := c3Verifier Pb.V F (fun l _ => l) (W Rnd).V
    ∃ P' : (l : ℕ) → (x : Str) → Strategy G (V'.sh l x),
      ProverStrict (compiledProtocol Pb V' P') ∧
      Gentle (compiledProtocol Pb V' P') Pb (fun l n => n ≤ q.eval l) := by sorry

end QCatCVQC
