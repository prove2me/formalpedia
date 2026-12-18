-- Prove2me | Theorems.hex_03.hex_3a.Thm_InterferenceDecision_proposition_4_1
-- name    : InterferenceDecision.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:57.059719+00:00
-- url     : https://prove2.me/theorems/033a53a6-da65-5f54-8512-08a055a5a9d6
-- title:
--   Proposition 4.1 — in an A/A experiment, given N₁, N₀ > 1, (ĜTE_N, V̂ar_N) has the same joint law as its value on uniformly permuted observations
-- statement:
--   In an A/A experiment ($Y\sim Q$ bounded with arbitrary joint law, $Z_i$ i.i.d. Bernoulli($a$), $0<a<1$, independent of $Y$), let $\sigma$ be a uniformly random permutation of $\{1,\dots,N\}$ independent of $(Y,Z)$ and $\tilde Y_i=Y_{\sigma(i)}$. Conditional on $N_1>1$ and $N_0>1$, the pair $(\widehat{GTE}_N,\widehat{Var}_N)$ and the pair $(\widetilde{GTE}_N,\widetilde{Var}_N)$ computed from $(Z,\tilde Y)$ have the same joint distribution.
--
--   Differences from the source:
--   - encoding: Y ∼ Q independent of Z, Z_i i.i.d. Bernoulli(a) (null (18)) → the joint law Q ⊗ Bernoulli(a)^{⊗N}: conditioning on an event A of Z is Σ_{ζ∈A} P(Z = ζ) ∫ ·(ζ, y) dQ(y) / P(Z ∈ A); reason: independence; same conditional expectations and laws
--   - reading: standing assumption of Section 4.1: sup_i |Y_i| ≤ M → BoundedObs Q: ∃ M, |Y_i| ≤ M for all i, Q-almost surely; reason: as stated on p. 19; Q is a probability measure on ℝ^N
--   - encoding: σ uniform on permutations, independent of (Y, Z) → the average (1/N!) Σ_σ of the laws of (ĜTE_N, V̂ar_N)(ζ, Y ∘ σ); reason: the law of a uniform independent permutation
--   - encoding: conditioning events {N_1 > 0, N_0 > 0}, {N_1 > 1, N_0 > 1} → for N < 2 (resp. N < 4) the event is empty and both sides are 0/0 = 0; reason: excludes nothing: the identities are meant for N for which the events are possible
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Proposition 4.1, p. 20

import Mathlib
import Definitions.hex_0f.hex_2e.Def_InterferenceDecision_AAGeneral

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Proposition 4.1** (arXiv:2410.06580v4, Proposition 4.1, p. 20). In an A/A experiment,
conditional on `N₁ > 1` and `N₀ > 1`, the pair `(ĜTE_N, V̂ar_N)` and the pair `(G̃TE_N, Ṽar_N)`
computed from `Ỹ_i = Y_{σ(i)}`, `σ` a uniformly random permutation independent of `(Y, Z)`, have the
same joint distribution. -/
theorem proposition_4_1 {N : ℕ} (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q]
    (hQ : BoundedObs Q) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    aaCondLaw Q a BothArms2 (fun ζ y => (gteHat ζ y, varHat ζ y)) =
      aaCondLawPerm Q a BothArms2 (fun ζ y => (gteHat ζ y, varHat ζ y)) := by sorry

end InterferenceDecision
