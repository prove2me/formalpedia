-- Prove2me | Theorems.hex_39.hex_e1.Thm_ObfArbQC_remark_1_generic
-- name    : ObfArbQC.remark_1_generic
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:09.267342+00:00
-- url     : https://prove2.me/theorems/39e1af0e-fc80-5fa5-9df5-6d50c0a68629
-- title:
--   Remark 1: the generic transformation from unitary ideal obfuscation and S-preserving strong PRUs
-- statement:
--   Assume
--
--   1. there is a quantum obfuscation scheme for $\mathcal Q_{\mathsf{unitary}}$ in the classical oracle model, functionality-preserving with reusability (Definition 4.3), that is simulation-secure in the sense of Theorem 4.6 ([HT25]): one stateful QPT simulator, given $(1^\lambda,1^p)$ and black-box access to $U$ and $U^\dagger$, for every QPT adversary and every circuit family implementing a unitary transformation $U$ up to negligible diamond error; and
--   2. there is one construction of $S$-preserving strong pseudorandom unitaries, uniform in the subspace (a single polynomial-time circuit generator on input $1^n$, $d$ in binary and the key; polynomial key length), which for every $d=n^{\omega(1)}$ with $d(n)\le 2^n$ is an $S$-preserving strong pseudorandom unitary for $S=\mathrm{span}\{|x\rangle:x\notin[d]\}$ (Definition 3.2; for $d=2^n$ this is a strong PRU).
--
--   Then there is an ideal obfuscation scheme for $\mathcal Q_{\mathsf{arbitrary}}$ in the classical oracle model under the ideal functionality of Figure 1, with every property of Theorem 4.10 (QPT, functionality preservation with and without reusability, robust simulation security, faithfulness).
--
--   Construction 2 uses its ingredients only as black boxes; any unitary ideal obfuscator can be plugged in (footnote 4).
--
--   Differences from the source:
--   - reading: Remark 1 and footnote 4: Construction 2 is a generic transformation of any ideal obfuscation scheme for unitary circuits → implication from the three ingredients of Construction 2 to the conclusion of Theorem 4.10; reason: the ingredients listed in Construction 2 (p. 32), with Theorem 4.6's notion and footnote 6's reusability
--   - reading: a strong PRU and a subspace-preserving strong PRU (Theorem 3.16) → one S-preserving strong PRU construction uniform in the subspace: a single polynomial-time generator, on input (1^n, d in binary, key), outputs the circuit, key length polynomial in n, and for every superpolynomial d ≤ 2^n the induced family is an S-preserving strong PRU (Definition 3.2); this includes the strong PRU (d(n) = 2^n); reason: Theorem 3.16's construction (Construction 1) is uniform in d, and Construction 2 needs the spsPRU for d = 2^{m'} - 2^n with n depending on the circuit, inside one QPT obfuscator; the separate strong-PRU hypothesis would be redundant
--   - generalization: F_Sim makes its queries to U and U^† in a fixed order (footnote 7: odd queries to U, even to U^†) → no alternation requirement on the simulator; reason: a scheme with the alternation property satisfies the weaker hypothesis
--   - reading: QPT adversary → non-uniform family of polynomial-size Clifford+T circuits; the assumption is against the same class; reason: the paper does not fix uniformity; non-uniform adversaries with non-uniform security assumptions is the standard pairing and the one under which non-uniform circuit families Q can be handled
--   - reading: QPT algorithms (QObf, QEval) and stateful QPT simulator → uniform: Clifford+T circuits generated in polynomial time from the classical inputs; QEval and the simulator are generated from the public (1^λ, 1^p); reason: QEval needs the parameters to evaluate; (1^λ, 1^p) is also what Ideal outputs at initialization
--   - reading: classical oracle F output by QObf → a classical description δ measured from QObf's output, evaluated by the scheme's polynomial-time algorithm, queried as |x,y⟩ ↦ |x, y ⊕ F(x)⟩; reason: an efficient classical function accessible by quantum queries
--   - reading: faithfulness: QPT algorithm implementing Ideal with negligible statistical error → every distinguisher making t(λ) ≤ poly(λ) forward and inverse queries has negligible advantage against the implementation generated with query budget 1^{t(λ)} (memory allocated for t(λ) queries, generated in time poly(λ, |Q|, t(λ))); reason: the functionality is interactive and stateful; Algorithm 1 stores one recorded pair per answered query, so its memory grows with the interaction, which a fixed-size memory models by a query budget
--   - encoding: Q_arbitrary → poly-width, poly-size families of Clifford+T circuits with the convention m ≥ n + 2n' of Definition 4.1; reason: the paper assumes the convention without loss of generality
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Remark 1, p. 5; footnote 4, p. 8; Construction 2, pp. 32-33; Theorem 4.6, p. 28 (PDF 5, 8, 28, 32-33)

import Mathlib
import Definitions.hex_f3.hex_c3.Def_ObfArbQC_SPRU_Defs
import Definitions.hex_22.hex_e0.Def_ObfArbQC_Obf_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Remark 1** (arXiv:2601.08969v2, p. 5; footnote 4, p. 8), the generic transformation: any
functionality-preserving, reusable ideal obfuscation scheme for `Q_unitary` in the sense of
Theorem 4.6 ([HT25]), together with one construction of `S`-preserving strong pseudorandom unitaries
that is uniform in the subspace (a single polynomial-time circuit generator receiving `1^n`, `d` in
binary and the key, polynomial key length) and is an `S`-preserving strong PRU for every
`d = n^{ω(1)}` with `d(n) ≤ 2^n` (including the strong PRU, `d(n) = 2^n`), yields an ideal
obfuscation scheme for `Q_arbitrary` in the classical oracle model under the ideal functionality of
Figure 1. -/
theorem remark_1_generic
    (hHT : ∃ Su : Scheme, IsQObfScheme Su IsQUnitary ∧ SimSecure Su htIdeal IsQUnitary unitaryT)
    (hSPS : ∃ (κ : ℕ → ℕ → ℕ) (U : (n D : ℕ) → Bits (κ n D) → QOp n)
        (circ : (n D : ℕ) → Bits (κ n D) → Prog 0 noPorts n n),
      (∃ g : Str → Str, PolyTimeComputable g ∧ ∀ n D (key : Bits (κ n D)),
        g (pairS (unary n) (pairS (encBin D) (toStr key))) = (circ n D key).enc) ∧
      (∃ q : Polynomial ℕ, ∀ n D, κ n D ≤ q.eval n) ∧
      ∀ d : ℕ → ℕ, SuperPoly d → (∀ n, d n ≤ 2 ^ n) →
        IsSPSPRU d ⟨fun n => κ n (d n), fun n => U n (d n), fun n => circ n (d n)⟩) :
    ∃ S : Scheme, IsQObfScheme S IsQArb ∧ IsIdealObf S fig1 IsQArb cptpT := by sorry

end ObfArbQC
