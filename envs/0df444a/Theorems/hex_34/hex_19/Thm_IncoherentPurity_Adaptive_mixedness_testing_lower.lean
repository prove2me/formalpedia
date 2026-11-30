-- Prove2me | Theorems.hex_34.hex_19.Thm_IncoherentPurity_Adaptive_mixedness_testing_lower
-- name    : IncoherentPurity.Adaptive.mixedness_testing_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:30:00.399137+00:00
-- url     : https://prove2.me/theorems/3419e1b3-437f-5d8d-b5ea-9e9f2fbabdc0
-- title:
--   Adaptive incoherent mixedness testing needs $\Omega(d^{3/2}/\eta^2)$ copies
-- statement:
--   **Mixedness testing needs $\Omega(d^{3/2}/\eta^2)$ copies, even adaptively.**
--
--   There are absolute constants $c,\eta_0>0$ and an integer $d_0>1$ with the following property. Let $d\ge d_0$ and $0<\eta\le\eta_0$. Consider any adaptive incoherent protocol on $N$ copies of an unknown $d$-dimensional state $\rho$. Such a protocol uses a classical seed and single-copy POVMs on arbitrary measurable outcome spaces, each chosen from the seed and all earlier outcomes. Suppose it is combined with a measurable acceptance event $A$ on transcripts, and that it
--
--   1. accepts the maximally mixed state with probability at least $2/3$: $\Pr_{I/d}(A)\ge2/3$, and
--   2. rejects with probability at least $2/3$ every state far from maximally mixed in Hilbert–Schmidt distance:
--   $$\Pr_\rho(A^{c})\ge\tfrac23\quad\text{whenever}\quad \Bigl\|\rho-\tfrac Id\Bigr\|_F^2>\frac{\eta^2}{d}.$$
--
--   Then
--   $$N\ \ge\ c\,\frac{d^{3/2}}{\eta^2}.$$
--
--   Since $\|X\|_1^2\le d\,\|X\|_F^2$, every state at trace distance more than $\eta$ from $I/d$ lies in the alternative class above. Hence this statement follows from the trace-distance form of Chen–Huang–Li–Liu's Theorem 6.1, which proves the $\Omega(d^{3/2}/\eta^2)$ bound for adaptive incoherent mixedness testing. Lee–Wadhwa use it in this Hilbert–Schmidt form, with $\eta^2=4\varepsilon$, to prove Proposition 5.2.
--
--   **Formalization Note** The squared Hilbert–Schmidt distance $\|\rho-I/d\|_F^2$ is the mission definition `excess`. The null hypothesis is quantified over states whose matrix equals $(1/d)I$.
-- source:
--   Sitan Chen, Brice Huang, Jerry Li, Allen Liu, Tight Bounds for Quantum State Certification with Incoherent Measurements, FOCS 2022, https://arxiv.org/abs/2204.07155 (v2), Theorem 6.1 p.14 (and Theorem 1.1 p.3); used in Lee–Wadhwa, Optimal Purity Estimation with Incoherent Measurements, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/66.pdf, proof of Proposition 5.2, p.15-16 (eq. 5.2)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Mixedness testing lower bound with adaptive incoherent measurements: Chen–Huang–Li–Liu, "Tight bounds for quantum state certification with incoherent measurements", FOCS 2022, arXiv:2204.07155v2, Theorem 6.1 (p.14), in the Hilbert–Schmidt form used in the proof of Proposition 5.2 of the pinned source (hash 7d80a6695c9c0b12bfa088a8f47d2a298b93f9fde9668867acfb4a95b19f03ce). -/
theorem mixedness_testing_lower : ∃ (c η₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < η₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ (N : ℕ) (P : Protocol d) (A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))), MeasurableSet A →
    (∀ ρ : State d, ρ.val = (1 / (d : ℝ)) • (1 : Op d) →
      ENNReal.ofReal (2/3 : ℝ) ≤ transcriptLaw P ρ N A) →
    (∀ ρ : State d, η^2 / (d : ℝ) < excess ρ.val →
      ENNReal.ofReal (2/3 : ℝ) ≤ transcriptLaw P ρ N Aᶜ) →
    c * ((d : ℝ) * Real.sqrt d / η^2) ≤ (N : ℝ) := by sorry

end IncoherentPurity.Adaptive
