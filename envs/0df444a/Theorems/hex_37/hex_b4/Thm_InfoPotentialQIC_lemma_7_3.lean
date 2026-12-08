-- Prove2me | Theorems.hex_37.hex_b4.Thm_InfoPotentialQIC_lemma_7_3
-- name    : InfoPotentialQIC.lemma_7_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:22.610301+00:00
-- url     : https://prove2.me/theorems/37b41441-7af7-5446-980f-c4c73f2118b5
-- title:
--   Lemma 7.3 — direct sum for QIC with per-coordinate error
-- statement:
--   Let $f:X\times Y\to\{0,1\}$, let $\nu$ be an input distribution, $0\le\varepsilon<1/2$, and let $\Pi$ be a valid pure protocol with at most $r$ messages computing $f^{\times k}$ with error at most $\varepsilon$ in each coordinate on every input. Then
--   $$\mathrm{QIC}(\Pi,\nu^{\otimes k})\ge k\,\mathrm{QIC}_r(f,\nu,\varepsilon),$$
--   where $\mathrm{QIC}_r(f,\nu,\varepsilon)$ requires correctness on every input, including inputs outside the support of $\nu$.
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - encoding: QIC_r(f, ν, ε), defined for 0 ≤ ε < 1/2 (Definition 2.12) → hypotheses 0 ≤ ε < 1/2; QIC_r as `sInf` of the real set {QIC(Π′, ν) : Π′ ∈ P_r(f, ε)}; reason: Definition 2.12 defines QIC_r only on this range; the set is bounded below by 0 and, under the hypotheses, nonempty
--   - generalization: k ≥ 1 instances of f and a message bound r ≥ 1 (Definition 2.12 defines QIC_r only for r ≥ 1) → any k, r : ℕ, including k = 0 and r = 0; reason: the extra instances are true and add nothing: at k = 0 the claim is 0 ≤ QIC(Π, ν^{⊗0}), and at r = 0 every admissible protocol has no message, so QIC_0(f, ν, ε) = 0 (`sInf` of a subset of {0}, or of ∅); on k, r ≥ 1 the statement is the source's
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 7.3, p. 24

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 7.3, p. 24. Let `ν` be an input distribution for
`f`, and let `Π` use at most `r` messages to compute `f^{×k}` with error at most `ε` in each
coordinate on every input. Then `QIC(Π, ν^{⊗k}) ≥ k QIC_r(f, ν, ε)`, where `QIC_r(f, ν, ε)` requires
correctness on every input, including inputs outside the support of `ν`. -/
theorem lemma_7_3 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (ν : X × Y → ℝ) (hν : IsDist ν) (k r : ℕ) (ε : ℝ) (hε₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) (P : PureProtocol (Fin k → X) (Fin k → Y) (Fin k → Bool)) (hP : P.IsValid)
    (hr : P.numMessages ≤ r) (herr : ∀ x y j, P.coordErrorProb f x y j ≤ ε) :
    k * QICr f ν r ε ≤ P.QIC (prodDist ν k) := by sorry

end InfoPotentialQIC
