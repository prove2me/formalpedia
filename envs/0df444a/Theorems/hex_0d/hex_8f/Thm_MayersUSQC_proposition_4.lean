-- Prove2me | Theorems.hex_0d.hex_8f.Thm_MayersUSQC_proposition_4
-- name    : MayersUSQC.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:00.824261+00:00
-- url     : https://prove2.me/theorems/0d8f3c01-1fd0-582c-a310-5853ae256f3a
-- title:
--   Proposition 4 — Bob measuring in $\tilde b$ leaves the law of $(v,k)$ unchanged
-- statement:
--   Fix the protocol parameters ($\delta>0$, $0<p_T\le1$, $\varepsilon>0$, $\tau>0$, $n_E^{\min},n_\Omega^{\min},m^{\max}$), a rule for $F$ and $m$, a public predicate $\mathcal X_1$, a strategy of Eve and a Bob detector satisfying the detector assumption. If Eve uses the same strategy in the intermediary protocol (Bob measures in $\tilde b$, equal to $b$ on $R$ and opposite outside $R$, while $b$ is announced and $E$, $T$ and the key are defined from $b$) as in the original protocol, the joint distribution of Eve's view $v$ and the key $k$ is the same in both protocols.
--
--   Differences from the source:
--   - reading: the statement has no hypothesis on Bob's detector → the detector assumption of p. 372 as a hypothesis; reason: the proof (p. 376) uses it ("We have obtained under this assumption …") and p. 372 calls it the only additional assumption of the proof
--   - encoding: detector assumption: for every state of H^B the distribution of (𝒟, h[R]) is the same for b and b̃ (p. 372) → equality of the operators Σ_{h with given (𝒟, h[R])} E^B_{h|b} and the same sum for b̃; reason: p. 376: the two forms are equivalent by linear algebra
--   - encoding: Eve's unitary U on H^A ⊗ H^B ⊗ H^E with her ancilla, after which Bob gets H^B and Eve keeps H^E and H^A (p. 375) → an isometry V : H^A → H^B ⊗ H^E (H^E may contain a copy of H^A) and a POVM on H^E indexed by all public data; reason: every unitary with a fixed ancilla state gives such an isometry and every isometry arises so
--   - reading: quantum systems H^A, H^B, H^E (Section 3.3 works with a finite orthonormal basis) → finite-dimensional spaces ℂ^bS, ℂ^e and finite outcome sets J; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
--   - generalization: r and m depend on d_T; F and K are determined in view of n_E, r and m (pp. 368–370) → F, r and m are arbitrary functions (a CodeRule) of the public data (a, b, R, g[R], 𝒟, h[R]) available before Step 5; reason: every rule of the paper is such a function; the statement holds for all of them
--   - generalization: 𝒳₁: d′ ≥ d_+(β) → an arbitrary predicate of the public data; reason: the paper's 𝒳₁ is such a predicate
--   - encoding: announced substrings g[R], h[R] → strings equal to g (resp. h) on R and ⊥ (none) outside R, together with R; reason: they carry the same information
--   - encoding: any realization of the BB84 states (Fig. 1: 0°, 90°, 45°, −45°) → |0⟩, |1⟩, (|0⟩ ± |1⟩)/√2; reason: the paper says the proof is the same for any realization; this is the one of Fig. 1
--   - reading: p_T > 0, the probability that a position is tested → 0 < p_T ≤ 1; reason: p_T is a probability
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 4, p. 374

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 4 (p. 374): if the algorithm used by
Eve to cheat in the intermediary protocol is the same as in the original protocol, the distribution
of probability of `(v, k)` is identical in both protocols. In the intermediary protocol Bob measures
in the bases `b̃` (equal to `b` on `R`, opposite outside `R`) while `b` is announced and `E`, `T` and
the key are defined from `b`. The hypothesis is the detector assumption of p. 372, which the proof
(p. 376) uses: the distribution of `(𝒟, h[R])` returned by Bob's measurement is the same for `b` and
`b̃`. The statement holds for every Eve strategy, every rule for `F` and `m`, and every extra public
validation predicate `𝒳₁`. -/
theorem proposition_4 (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (hB : IsBobDetector B)
    (hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) :
    origLaw P rule X1 B S true = origLaw P rule X1 B S false := by sorry

end MayersUSQC
