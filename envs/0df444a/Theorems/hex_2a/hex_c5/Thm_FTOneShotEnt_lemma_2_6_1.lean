-- Prove2me | Theorems.hex_2a.hex_c5.Thm_FTOneShotEnt_lemma_2_6_1
-- name    : FTOneShotEnt.lemma_2_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:34.407879+00:00
-- url     : https://prove2.me/theorems/2ac5e9d2-b222-5df9-baf6-3b7f395f6fe9
-- title:
--   Lemma 2.6.1 — local stochastic noise and circuits with quantum input and output
-- statement:
--   Let $E$ be local stochastic noise (a random comb) of strength $p\in[0,1]$ on a circuit $C$, and let $L\subseteq\mathrm{Loc}(C)$ be a set of locations.
--
--   1. The probability that $E$ acts non-trivially is bounded by
--   $$\Pr[E\bowtie C\neq C]\le|\mathrm{Loc}(C)|\,p .$$
--   2. For the localization $E\!\restriction_L$,
--   $$\Pr\big[E\bowtie C\neq E\!\restriction_L\bowtie C\big]\le|\mathrm{Loc}(C)\setminus L|\,p .$$
--   3. If $\tilde E$ is also local stochastic noise of strength $p$ on $C$ and $E\!\restriction_L=\tilde E\!\restriction_L$, then
--   $$\Pr\big[E\bowtie C\neq\tilde E\bowtie C\big]\le2|\mathrm{Loc}(C)\setminus L|\,p .$$
--
--   These union bounds control how much a fault-tolerant construction is disturbed by noise on a small set of extra locations (used for the idle and preparation parts of $C_{\rm Bell}$).
--
--   **Formalization Note** Noisy executions are compared as CPTP maps on all qubits; probabilities are outer measures.
--
--   Differences from the source:
--   - encoding: circuits over a valid set of instruments and classically controlled channels (Definitions 2.2.1-2.2.3) → layers of identities, |0⟩-preparations, labelled computational-basis measurements, one-/two-qubit unitaries and classically controlled unitaries on a partition of the qubits; reason: these are the operations of every circuit in the paper (Sections 2.1, 3, 4.1, 5.1); measurement labels keep classical control intact under layer shifts
--   - reading: E ▷◁ C ≠ C for a circuit with quantum input and output → inequality of the CPTP maps on all qubits; reason: equal maps on all qubits give equal input-output maps, so the bound is the stronger one
--   - encoding: random Pauli fault with Pr[W ⊆ supp F] ≤ p^|W|, p ∈ [0,1] → measurable fault-valued map on a probability space, inequality for every real p, 0 ≤ p ≤ 1 where the strength is quantified; reason: same random variables; for p ≥ 1 the inequality holds for every fault
--   - encoding: Pr over a random comb → outer measure of the event on the probability space; reason: no measurability of the comb-valued map is assumed; for measurable events it is the probability
-- source:
--   arXiv:2604.05870v1, Lemma 2.6.1, p. 19

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Lemma 2.6.1 (arXiv:2604.05870v1, p. 19), for general local stochastic noise `E` (random combs)
of strength `p` on a circuit `C`: (i) `Pr[E ▷◁ C ≠ C] ≤ |Loc(C)| p`; (ii) for every set `L` of
locations, `Pr[E ▷◁ C ≠ E↾L ▷◁ C] ≤ |Loc(C) \ L| p`; (iii) if two local stochastic noises `E, Ẽ`
of strength `p` have equal localizations `E↾L = Ẽ↾L`, then `Pr[E ▷◁ C ≠ Ẽ ▷◁ C] ≤ 2 |Loc(C) \ L| p`.
Noisy executions are compared as CPTP maps on all qubits. -/
theorem lemma_2_6_1 {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V) (hC : C.WellFormed)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ E : Ω → Comb C, IsLocalStochasticComb μ E p →
        μ {ω | (E ω).noisyChannel ≠ C.channel} ≤ ENNReal.ofReal (Fintype.card (Loc C) * p)) ∧
    (∀ (E : Ω → Comb C) (L : Finset (Loc C)), IsLocalStochasticComb μ E p →
        μ {ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel} ≤
          ENNReal.ofReal ((Finset.univ \ L).card * p)) ∧
    (∀ (E E' : Ω → Comb C) (L : Finset (Loc C)), IsLocalStochasticComb μ E p →
        IsLocalStochasticComb μ E' p → (∀ ω, (E ω).restrict L = (E' ω).restrict L) →
        μ {ω | (E ω).noisyChannel ≠ (E' ω).noisyChannel} ≤
          ENNReal.ofReal (2 * (Finset.univ \ L).card * p)) := by sorry

end FTOneShotEnt
