-- Prove2me | Theorems.hex_1d.hex_a6.Thm_QCatCVQC_theorem_14
-- name    : QCatCVQC.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:44.866983+00:00
-- url     : https://prove2.me/theorems/1da6559d-2482-590b-8c46-1aeafa5fab31
-- title:
--   Theorem 14 — sequential soundness amplification
-- statement:
--   Let $(P,V)$ be a CVQC with check-round completeness $c$ and $(\eta,s)$-testable soundness, where $\eta$ and $\Delta=c-s$ are at least $1/\mathrm{poly}(\lambda,|x|)$. Then compiling $(P,V)$ by Construction 4 gives $\mathrm{negl}(\lambda)$ soundness error.
--
--   The proof (pp. 51–55) also establishes a knowledge conclusion: if the repeated protocol is a $(d^*,s,\delta^*)$-testable argument of knowledge for $\mathcal R$ (up to negligible losses), $\delta^*$ inverse polynomial and $\eta\le1/(n^{d^*}\lambda^{d^*})$, then the repeated protocol is an argument of knowledge for $\mathcal R$ with $p_{\mathrm{ext}}\ge\frac{\delta^*\Delta}{12}(p_{\mathrm{acc}}-\nu)$ on instances $\lambda<n\le q(\lambda)$.
--
--   Differences from the source:
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - reading: computational soundness s (soundness error negl(λ)) → acceptance at most s + ν_{P*}(λ) with ν negligible for each QPT prover; reason: computational guarantees allow a negligible loss depending on the efficient prover (p. 44); s + negl and s denote the same predicate
--   - generalization: hypothesis: (η, s)-testable soundness (Definition 7, every λ) → required only for sufficiently large λ (a threshold per prover); reason: weaker hypothesis; Definition 7 implies it, so the statement specializes to the source
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - generalization: conclusion: negligible soundness error → also the knowledge conclusion proved on pp. 51–55 (second conjunct); reason: Theorem 11's argument-of-knowledge bullet uses it; the first conjunct is the printed statement
--   - reading: (P, V) is a CVQC → its verifier is PPT; check-round completeness c (Definition 5 for the check branch); reason: the parts of Definition 5 the statement uses
--   - encoding: c, s, η probabilities, η ∈ (0, 1] → hypotheses 0 ≤ s, c ≤ 1, 0 < η ≤ 1; reason: Definition 7's ranges made explicit
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 51 (PDF 54), Theorem 14; pp. 51-55 (PDF 54-58), proof

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 14 (Sequential Soundness Amplification)** (arXiv:2602.09282v2, p. 51, PDF 54). Let `(P, V)`
be a CVQC with check-round completeness `c` and `(η, s)`-testable soundness, where `η` and `Δ = c − s` are
both at least `1/poly(λ, |x|)`. Then the result of compiling `(P, V)` via Construction 4 has `negl(λ)`
soundness error.

Second conjunct (the knowledge conclusion proved on pp. 51–55): if the base protocol is a
`(d*, s, δ*)`-testable argument of knowledge for `R` (up to negligible losses) with `δ*` inverse
polynomial and `η ≤ 1/(n^{d*} λ^{d*})`, then the repeated protocol is an `(δ*Δ/12)`-argument of
knowledge for `R` (Definition 6) on instances `λ < n ≤ q(λ)`. -/
theorem theorem_14 (G : GateSet) (L : PromiseLang) (Vq : QMAVerifier G) (a : ℕ → ℝ) (q : Polynomial ℕ)
    (Pb : Protocol G) (c s η : ℕ → ℕ → ℝ) (hV : VerifierPPT Pb.V)
    (hc : CheckComplete Pb Vq L a (fun l n => n ≤ q.eval l) c)
    (hts : TestableSoundEv (G := G) Pb.V L (fun l n => n ≤ q.eval l) η s)
    (hη : InvPolyLB2 η ∧ ∀ l n, 0 < η l n ∧ η l n ≤ 1) (hΔ : InvPolyLB2 fun l n => c l n - s l n)
    (hcs : ∀ l n, 0 ≤ s l n ∧ c l n ≤ 1) :
    SoundNegl (G := G) (c4Verifier Pb.V c s η) L (fun l n => n ≤ q.eval l) (fun _ _ => 0) ∧
    ∀ (Rl : Relation) (d : ℕ) (δs : ℕ → ℕ → ℝ),
      IsTAoKNegl (G := G) Pb.V Rl L (fun l n => n ≤ q.eval l) d s δs → InvPolyLB2 δs →
      (∀ l n, η l n ≤ theta d l n) →
      IsAoK (G := G) (c4Verifier Pb.V c s η) Rl (fun l n => l < n ∧ n ≤ q.eval l)
        (fun l n => δs l n * (c l n - s l n) / 12) := by sorry

end QCatCVQC
