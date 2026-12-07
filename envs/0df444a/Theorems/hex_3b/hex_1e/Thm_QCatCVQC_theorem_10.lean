-- Prove2me | Theorems.hex_3b.hex_1e.Thm_QCatCVQC_theorem_10
-- name    : QCatCVQC.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:39.552605+00:00
-- url     : https://prove2.me/theorems/3b1e647c-0213-528c-a507-d2182581aa31
-- title:
--   Theorem 10 — the gentle compiler
-- statement:
--   Let $\mathcal L\in\mathsf{QMA}_{a,b}$ with verifier $V_{\mathsf{QMA}}$, and assume a dual-mode trapdoor family with $(1-\delta_1)$-state recovery and a $(1-\delta_2)$-witness-preserving argument for NP. The compiler of Construction 3 turns any non-adaptive CVQC $(P,V)$ with a strict polynomial-time prover into a CVQC $(P',V')$ for $\mathcal L$ that is $(1-\Delta)$-gentle w.r.t. $(P,V)$ with
--
--   $$\Delta=\nu_{\mathrm{recovery}}+\sum_{i=1}^{\ell}d_i+\Gamma_{\mathrm{NP}},$$
--
--   where $d_i$ bounds the averaged half-diamond recovery error of the $i$-th message on a good key and $\Gamma_{\mathrm{NP}}$ bounds the NP argument's joint preservation error; one may take $d_i\le\delta_1+\beta$ and $\Gamma_{\mathrm{NP}}\le\delta_2+\mu_2$. Moreover:
--
--   1. computational soundness $s$ becomes $s+\mathrm{negl}(\lambda)$, and $(\eta,s)$-testable soundness becomes $(\eta/2,s+\mathrm{negl}(\lambda))$-testable soundness for sufficiently large $\lambda$;
--   2. completeness $c$ becomes $c-\mathrm{negl}(\lambda)$, with any single witness;
--   3. communication and computation overhead are polynomial;
--   4. a $(d,s,\delta)$ testable argument of knowledge becomes a $(d+1,s+\mathrm{negl},\delta-\mathrm{negl})$ one;
--   5. accuracy (p. 35): for every polynomial accuracy parameter $h\ge\lambda$, under LWE the instantiation of Sections 4 and 5 (a dual-mode family at a polynomial security-parameter schedule $\ge\lambda$ and witness-preserving NP arguments) yields a $(1-2^{-h})$-gentle compiled protocol with a PPT verifier and a strict polynomial-time honest prover.
--
--   Differences from the source:
--   - reading: Construction 3 (its honest prover and verifier) → the verifier of Construction 3 exactly; existence of an efficient honest prover for it; reason: Construction 3's honest prover uses implementation subroutines (reversible circuits for PPT predicates, state preparations) fixed only up to approximation; the verifier, which carries soundness, is defined exactly
--   - encoding: f_pp evaluated on the answer a_i → a_i padded with zeros to F's input length N(λ), assumed ≥ the base answer length; reason: X = {0,1}^N must contain the message; padding changes no message
--   - encoding: the base verifier's internal state st → st = the base coins r; reason: V_1 is a deterministic function of the coins, so the coins determine V_2(st, ·)
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - generalization: hypothesis: (η, s)-testable soundness (Definition 7, every λ) → required only for sufficiently large λ (a threshold per prover); reason: weaker hypothesis; Definition 7 implies it, so the statement specializes to the source
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: a (1 − δ₂)-witness-preserving argument for NP → for every NP relation R, W R is a (1 − δ₂)-witness-preserving argument with some negligible μ₂ and negligible soundness; reason: 'argument for NP' read as one argument per NP language
--   - reading: d_i bounds the error of the i-th message; Γ_NP bounds the NP error → for every bound d on the averaged recovery error of good keys (the same for all messages, which have one padded length) and every bound Γ on the NP error: Δ = ν_recovery + ℓ·d + Γ; reason: Σ_i d_i with equal bounds
--   - reading: the accuracy parameter h and the instantiation Δ ≤ Γ = K2^{−8κ} + M2^{−4κ} + ε_aux ≤ 2^{−h} (p. 35) → the generic compiler runs F at security parameter λ (its accuracy is that of the given primitives); a separate conjunct states that for every polynomial h ≥ λ, under LWE, some dual-mode family at a polynomial schedule lp₀ ≥ λ and some witness-preserving NP arguments make the compiled protocol (1 − 2^{−h})-gentle; reason: h only selects the lattice parameter κ of the instantiation, whose intermediate quantities K, M, ε_aux are internal to the proof
--   - reading: overhead polynomial in |x|, λ, h and the size of the base protocol → VerifierPPT V', strict uniform P', and a polynomial p (depending on the base protocol) with |P'| ≤ p(λ + |x| + |P| + mem P); reason: the base verifier's predicate enters the overhead
--   - generalization: (d, s, δ) testable argument of knowledge for the relation of V_QMA → for every relation R; reason: the reduction is relation-independent
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 34-35 (PDF 37-38), Theorem 10 and the accuracy paragraph

import Mathlib
import Definitions.hex_f1.hex_29.Def_QCatCVQC_Gentle_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 10** (arXiv:2602.09282v2, pp. 34–35, PDF 37–38). Let `L ∈ QMA_{a,b}` with verifier
`V_QMA`. Assume a dual-mode trapdoor function family with `(1 − δ₁)`-state recovery and a
`(1 − δ₂)`-witness-preserving argument for NP. Then the compiler of Construction 3 converts any
non-adaptive CVQC `(P, V)` w.r.t. `V_QMA` with a strict polynomial-time prover into a CVQC `(P', V')`
for `L` which is `(1 − Δ)`-gentle with respect to `(P, V)`,
`Δ = ν_recovery + Σ_{i=1}^ℓ d_i + Γ_NP`, where `d_i` bounds the averaged half-diamond recovery error
of the `i`-th message on a good key and `Γ_NP` bounds the NP argument's joint preservation error (one
may take `d_i ≤ δ₁ + β`, `Γ_NP ≤ δ₂ + μ₂`). Moreover:
1. computational soundness `s` becomes `s + negl(λ)`; `(η, s)`-testable soundness becomes
   `(η/2, s + negl(λ))`-testable soundness for sufficiently large security parameters;
2. completeness `c` becomes `c − negl(λ)` for every `x ∈ L_yes`, with any single witness;
3. the communication and computational overhead are polynomial;
4. a `(d, s, δ)` testable argument of knowledge becomes a `(d + 1, s + negl(λ), δ − negl(λ))` one.

Accuracy (p. 35, PDF 38): for every polynomial accuracy parameter `h ≥ λ`, under LWE the
instantiation of Sections 4 and 5 (a dual-mode family run at a polynomial security parameter
`lp₀(λ, |x|) ≥ λ`, and witness-preserving NP arguments) gives a `(1 − 2^{−h})`-gentle compiled protocol
with a PPT verifier and a strict polynomial-time honest prover.

Formalized for the verifier of Construction 3 (messages padded to the input length of `F`, `F` run at
security parameter `λ`) and an honest prover for it; instances `|x| ≤ q(λ)`. -/
theorem theorem_10 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang) (Vq : QMAVerifier G) (a b : ℕ → ℝ)
    (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (F : DMTF G) (W : NPRel → Protocol G)
    (Pb : Protocol G) (hVb : VerifierPPT Pb.V) (hNA : NonAdaptive Pb.V) (hPb : ProverStrict Pb)
    (hin : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (hFN : ∀ l n, n ≤ q.eval l → (Pb.V.shape l n).alen ≤ F.N l)
    (δ₁ δ₂ : ℕ → ℝ) (hF : F.StateRecovery δ₁)
    (hW : ∀ R : NPRel, R.IsNP → ∃ μ₂ : ℕ → ℝ, IsWPA (W R) R δ₂ μ₂ (fun _ _ => 0)) :
    let Rnd := ndRel Pb.V F (fun l _ => l)
    let V' := c3Verifier Pb.V F (fun l _ => l) (W Rnd).V
    ∃ P' : (l : ℕ) → (x : Str) → Strategy G (V'.sh l x),
      let Pc' := compiledProtocol Pb V' P'
      -- `(1 − Δ)`-gentleness with `Δ = ν_recovery + Σ_i d_i + Γ_NP`
      (∀ d Γ : ℕ → ℝ, (∀ l key, F.goodRec l key → F.avgErr l key.1 key.2 ≤ d l) →
        NPErrBound (W Rnd) Rnd Γ →
        GentleWrt Pc' Pb (fun l n => n ≤ q.eval l)
          (fun l n => F.νrec l + (Pb.V.shape l n).rounds * d l + Γ l)) ∧
      (∀ l key, F.goodRec l key → F.avgErr l key.1 key.2 ≤ δ₁ l + F.β l) ∧
      (∀ μ₂ : ℕ → ℝ, IsWPA (W Rnd) Rnd δ₂ μ₂ (fun _ _ => 0) →
        NPErrBound (W Rnd) Rnd (fun l => δ₂ l + μ₂ l)) ∧
      -- 1. computational soundness
      (∀ s : ℕ → ℕ → ℝ, SoundNegl (G := G) Pb.V L (fun l n => n ≤ q.eval l) s →
        SoundNegl (G := G) V' L (fun l n => n ≤ q.eval l) s) ∧
      (∀ η s : ℕ → ℕ → ℝ, InvPolyLB2 η → (∀ l n, 0 < η l n ∧ η l n ≤ 1) →
        TestableSoundEv (G := G) Pb.V L (fun l n => n ≤ q.eval l) η s →
        TestableSoundNegl (G := G) V' L (fun l n => n ≤ q.eval l) (fun l n => η l n / 2) s) ∧
      -- 2. completeness with a single witness
      (∀ c : ℕ → ℕ → ℝ, Complete Pb Vq L a (fun l n => n ≤ q.eval l) c →
        ∃ ν : ℕ → ℝ, Negligible ν ∧
          Complete Pc' Vq L a (fun l n => n ≤ q.eval l) (fun l n => c l n - ν l)) ∧
      -- 3. complexity
      VerifierPPT V' ∧ ProverStrict Pc' ∧
      (∃ p : Polynomial ℕ, ∀ l x, (P' l x).size + (P' l x).mem ≤
        p.eval (l + x.length + (Pb.P l x).size + (Pb.P l x).mem)) ∧
      -- 4. testable argument of knowledge
      (∀ (Rl : Relation) (d : ℕ) (s δ : ℕ → ℕ → ℝ),
        IsTAoK (G := G) Pb.V Rl L (fun l n => n ≤ q.eval l) d s δ →
        IsTAoKNegl (G := G) V' Rl L (fun l n => n ≤ q.eval l) (d + 1) s δ) ∧
      -- accuracy parameter `h` (p. 35, PDF 38): the instantiation from Sections 4 and 5 is
      -- `(1 − 2^{−h})`-gentle, with polynomial overhead
      (∀ h : ℕ → ℕ, PolyBounded h → (∀ l, l ≤ h l) →
        UnderLWE G (∃ (F₀ : DMTF G) (lp₀ : ℕ → ℕ → ℕ) (W₀ : NPRel → Protocol G),
          F₀.IsDMTF ∧ PolyBounded2 lp₀ ∧ (∀ l n, l ≤ lp₀ l n) ∧
          (∀ l n, n ≤ q.eval l → (Pb.V.shape l n).alen ≤ F₀.N (lp₀ l n)) ∧
          (∀ R : NPRel, R.IsNP → ∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧
            IsWPA (W₀ R) R μ₁ μ₂ (fun _ _ => 0)) ∧
          let V₀ := c3Verifier Pb.V F₀ lp₀ (W₀ (ndRel Pb.V F₀ lp₀)).V
          ∃ P₀ : (l : ℕ) → (x : Str) → Strategy G (V₀.sh l x),
            VerifierPPT V₀ ∧ ProverStrict (compiledProtocol Pb V₀ P₀) ∧
            GentleWrt (compiledProtocol Pb V₀ P₀) Pb (fun l n => n ≤ q.eval l)
              (fun l _ => 1 / 2 ^ h l))) := by sorry

end QCatCVQC
