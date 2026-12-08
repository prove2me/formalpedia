-- Prove2me | Theorems.hex_22.hex_a4.Thm_BipartiteQS_InfoGain_corollary_4_28
-- name    : BipartiteQS.InfoGain.corollary_4_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:48.503794+00:00
-- url     : https://prove2.me/theorems/22a4fccd-d9f2-5bcb-8d82-9b32c9a8c01b
-- title:
--   Corollary 4.28 — Eve's Holevo and accessible information gains are both ≤ 4√ε log d + 2μ(2√ε) (corrected: ε ≤ 1/4 or bound ≥ log d for χ, ≥ ½ log d for I_acc)
-- statement:
--   In the setup of Theorem 4.27 ($U$ a Fourier transform of a finite abelian group $G$, $d=|G|$, $E=\{\tfrac1{2d},U_r|i\rangle\}$ with states $|\psi_i\rangle$, Eve's quantum operation $\Lambda:S\to\tilde S\otimes E$, forwarded states $\sigma_i=\operatorname{Tr}_E\Lambda(|\psi_i\rangle\langle\psi_i|)$ with $\sum_i\tfrac1{2d}\langle\psi_i|\sigma_i|\psi_i\rangle\ge1-\epsilon$), let $\tilde E_E=\{\tfrac1{2d},\operatorname{Tr}_{\tilde S}\Lambda(|\psi_i\rangle\langle\psi_i|)\}$ be the ensemble on Eve's system. Then
--   $$\chi(\tilde E_E)\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon)\quad\text{whenever }\epsilon\le\tfrac14\text{ or }\log d\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon),$$
--   $$I_{acc}(\tilde E_E)\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon)\quad\text{whenever }\epsilon\le\tfrac14\text{ or }\tfrac12\log d\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon),$$
--   where $\mu(x)=\min\{-x\log x,\tfrac1e\}$, logarithms are to base 2, and $I_{acc}$ is the maximum of $I(X;Y)$ over all measurements on $\tilde E_E$.
--
--   Differences from the source:
--   - correction: ε unrestricted (any disturbance ε) → χ clause under ε ≤ 1/4 ∨ log d ≤ 4√ε log d + 2μ(2√ε); I_acc clause under ε ≤ 1/4 ∨ ½ log d ≤ 4√ε log d + 2μ(2√ε) (the hypothesis hε; the χ condition is the antecedent of the first conjunct); reason: for ε > 1/4 the argument x = 2√ε of μ exceeds 1, μ(x) < 0 and the bound equals 2x log(d/x); by data processing χ(Ẽ_E) ≤ χ(E) = log d and I_acc(Ẽ_E) ≤ I_acc(E) = ½ log d (Corollary 4.23, p. 146, for the Fourier transform of any finite abelian group; relabelling columns does not change I_acc), so each clause holds whenever the bound is at least its maximum; for 1/4 < ε ≤ 1 − 1/d the bound 2x log(d/x) (x = 2√ε ∈ (1, 2)) is at least log d (concave in x, checked at both ends); otherwise ε > 1 − 1/d and each clause fails exactly when the bound is below its maximum: d = 1 (χ = 0 and the trivial measurement gives I(X;Y) = 0, bound negative), and for d ≥ 2 Eve keeping S (Λ(ρ) = |0⟩⟨0| ⊗ ρ) gives fidelity 1/d ≥ 1 − ε, Ẽ_E = E, χ(Ẽ_E) = log d and, measuring in the computational basis, I(X;Y) = ½ log d (d = 2, ε = 1: 1 > 4 + 2μ(2) = 0 and ½ > 0); for ε ≤ 1/4 the printed proof goes through with Lemma 4.26 as corrected; excluded cases: exactly the failing ones, for each clause separately
--   - generalization: U the Fourier transform of dimension d (of Z_d), or more generally the Fourier transform of any finite Abelian group labelling the states of E_0 (p. 151) → IsFourierTransform U: U h g = χ_g(h)/√|G| for some bijection g ↦ χ_g of a finite abelian group G (|G| = d) onto its characters, not required to be a group isomorphism; reason: specializes to the Fourier transform of Z_d (χ_g(h) = e^{2πigh/d}) and of Z_2^n (H^⊗n); any such U is a Fourier transform with its columns relabelled, which only permutes the labels i of E_1 and leaves the hypothesis and the conclusion unchanged
--   - encoding: a setup identical to Theorem 4.27 (Alice's purifying reference A, Eve's quantum operation, E, Ẽ); Ẽ_E the ensemble on Eve's system → the same Λ : S → S̃ ⊗ E (CPTP) and fidelity hypothesis; Ẽ_E = {1/(2d), Tr_S̃ Λ(|ψ_i⟩⟨ψ_i|)}; the reference A is not bound; reason: neither χ(Ẽ_E) nor I_acc(Ẽ_E) depends on A, which can always be chosen; same instances
--   - encoding: I_acc(Ẽ_E) = max_M I(X;Y) ≤ bound (Theorem 0.4, p. xx) → every value I(X;Y) of a POVM with finitely many outcomes (Fin n) is ≤ bound; reason: an upper bound on the maximum is an upper bound on all values; attainment of the maximum is not needed; same content
--   - encoding: logarithms to base 2 (p. xviii); μ(x) = min{−x log x, 1/e} as printed → published vnEntropy; Shannon entropy via Real.negMulLog / log 2; Real.logb 2; fannesMu; d = Fintype.card G; reason: Lean convention; same values
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 4.28, p. 152

import Mathlib
import Definitions.hex_6e.hex_57.Def_BipartiteQS_InfoGain_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel

namespace BipartiteQS.InfoGain

open QAlgorithms

/-- Corollary 4.28, Christandl 2006, arXiv:quant-ph/0604183v1, p. 152 (corrected: the Holevo
bound for `ε ≤ 1/4` or the bound at least `log d`; the accessible-information bound for `ε ≤ 1/4`
or the bound at least `½ log d`).
In the setup of Theorem 4.27 (`U` a Fourier transform of the finite abelian group `G`,
`d = |G|`, `E = {1/(2d), U_r|i⟩}`, Eve's quantum operation `Λ : S → S̃E` with
`Σ_i (1/(2d)) ⟨ψ_i|σ_i|ψ_i⟩ ≥ 1 − ε`, `σ_i = Tr_E Λ(|ψ_i⟩⟨ψ_i|)`), Eve's ensemble
`Ẽ_E = {1/(2d), Tr_{S̃} Λ(|ψ_i⟩⟨ψ_i|)}` obeys
`χ(Ẽ_E) ≤ 4√ε log d + 2μ(2√ε)` whenever `ε ≤ 1/4` or `log d ≤ 4√ε log d + 2μ(2√ε)`, and
`I_acc(Ẽ_E) ≤ 4√ε log d + 2μ(2√ε)` (every measurement's mutual information `I(X;Y)` is at most
the bound) whenever `ε ≤ 1/4` or `½ log d ≤ 4√ε log d + 2μ(2√ε)`. -/
theorem corollary_4_28 {G E : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype E] [DecidableEq E]
    (U : Matrix G G ℂ) (hU : IsFourierTransform U)
    (Λ : Superop G (G × E)) (hΛ : IsChannel Λ)
    (ε : ℝ) (hε : ε ≤ 1 / 4 ∨
      Real.logb 2 (Fintype.card G : ℝ) / 2 ≤
        4 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) + 2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε))
    (hfid : 1 - ε ≤ ∑ x : G × Fin 2, mixedEnsembleWeight G x *
      overlap (mixedEnsembleState U x) (traceRight (Λ (mixedEnsembleState U x)))) :
    ((ε ≤ 1 / 4 ∨
        Real.logb 2 (Fintype.card G : ℝ) ≤
          4 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) + 2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε)) →
      holevoChi (mixedEnsembleWeight G) (fun x => traceLeft (Λ (mixedEnsembleState U x))) ≤
        4 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) + 2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε)) ∧
      ∀ v ∈ accessibleValues (mixedEnsembleWeight G)
          (fun x => traceLeft (Λ (mixedEnsembleState U x))),
        v ≤ 4 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) +
          2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε) := by sorry

end BipartiteQS.InfoGain
