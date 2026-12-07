-- Prove2me | Theorems.hex_0f.hex_27.Thm_ObfArbQC_ideal_implies_io
-- name    : ObfArbQC.ideal_implies_io
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:30.293454+00:00
-- url     : https://prove2.me/theorems/0f2788d1-04d5-5dea-a119-d91f2b82103a
-- title:
--   Section 4.1: ideal obfuscation implies indistinguishability obfuscation
-- statement:
--   Let $(\mathsf{QObf},\mathsf{QEval})$ be a quantum obfuscation scheme for a class $\mathcal Q$ in the classical oracle model (Definition 4.3) that achieves ideal obfuscation (Definition 4.5) under some family of ideal functionalities $\{\mathsf{Ideal}_{\lambda,p,\Phi}\}$. Then it achieves indistinguishability obfuscation (Definition 4.4): for every QPT adversary $\mathcal A$ and all $Q,Q'\in\mathcal Q$ with the same parameter and $\|Q(\cdot)-Q'(\cdot)\|_\diamond\le\mathsf{negl}(\lambda)$,
--   $$\Big|\Pr_{(\tilde\psi,F)\leftarrow\mathsf{QObf}(1^\lambda,Q)}\big[1\leftarrow\mathcal A^F(\tilde\psi)\big]-\Pr_{(\tilde\psi,F)\leftarrow\mathsf{QObf}(1^\lambda,Q')}\big[1\leftarrow\mathcal A^F(\tilde\psi)\big]\Big|=\mathsf{negl}(\lambda).$$
--
--   Hence the scheme of Theorem 4.10 is also a (robust) indistinguishability obfuscator for $\mathcal Q_{\mathsf{arbitrary}}$.
--
--   Differences from the source:
--   - generalization: a class Q of quantum circuits → any predicate on circuit families; reason: the argument uses no property of the class
--   - reading: the simulator gets black-box access to Ideal_{λ,p,Φ} (including its initialization output) → the simulator is generated from (1^λ, 1^p) and has forward and inverse black-box access; reason: Figure 1 and the pseudo-deterministic example output (1^λ, 1^p) at initialization; for a family that outputs less, the Lean hypothesis is weaker and the implication stronger
--   - reading: QPT adversary → non-uniform family of polynomial-size Clifford+T circuits; the assumption is against the same class; reason: the paper does not fix uniformity; non-uniform adversaries with non-uniform security assumptions is the standard pairing and the one under which non-uniform circuit families Q can be handled
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Section 4.1, p. 28 (PDF 28); Definitions 4.4, 4.5, pp. 26-27

import Mathlib
import Definitions.hex_22.hex_e0.Def_ObfArbQC_Obf_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Section 4.1** (arXiv:2601.08969v2, p. 28): every quantum obfuscation scheme achieving ideal
obfuscation (Definition 4.5) for a class, under any family of ideal functionalities, achieves
indistinguishability obfuscation (Definition 4.4) for that class. -/
theorem ideal_implies_io (S : Scheme) (I : IdealFamily) (Cls : (ℕ → PCirc) → Prop)
    (hS : IsQObfScheme S Cls) (hI : IsIdealObf S I Cls cptpT) : IsIO S Cls := by sorry

end ObfArbQC
