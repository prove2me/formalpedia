-- Prove2me | Theorems.hex_44.hex_98.Thm_EthierKurtz_tid_fdd_unique_of_shifted_one_dim_unique
-- name    : EthierKurtz.tid_fdd_unique_of_shifted_one_dim_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:13:50.497921+00:00
-- url     : https://prove2.me/theorems/449881ed-9f3d-4782-a310-359b166ed9b1
-- title:
--   One-dimensional uniqueness for all time-shifted problems implies finite-dimensional uniqueness
-- statement:
--   This is the time-inhomogeneous version of Ethier–Kurtz, Chapter 4, Theorem 4.2: for martingale problems, uniqueness of one-dimensional distributions implies uniqueness of all finite-dimensional distributions.
--
--   Let $E=\mathbb R^d$ and let $a:[0,\infty)\times E\to L(E)$, $b:[0,\infty)\times E\to E$ be arbitrary coefficient fields (no regularity is assumed). For $r\ge0$ write $a_r(t,x)=a(r+t,x)$ and $b_r(t,x)=b(r+t,x)$ for the time-shifted coefficients, and use the solution notion `SolvesTimeInhomogeneousDiffusion` (jointly measurable process, prescribed initial law, and the martingale identities against bounded continuous finite-history tests).
--
--   **Hypothesis.** For every $r\ge0$ and every probability measure $\nu$ on $E$, any two solutions $X$ (under $P$) and $Y$ (under $Q$) of the martingale problem for $(a_r,b_r,\nu)$ satisfy $P\circ X_t^{-1}=Q\circ Y_t^{-1}$ for all $t\ge0$.
--
--   **Claim.** Then for every $\mu$, any two solutions $X$, $Y$ of the problem for $(a,b,\mu)$ on probability spaces $(\Omega,P)$, $(\Omega',Q)$ have the same finite-dimensional distributions: for all $n$ and all times $t_1,\dots,t_n\ge0$,
--   $$P\circ(X_{t_1},\dots,X_{t_n})^{-1}=Q\circ(Y_{t_1},\dots,Y_{t_n})^{-1}.$$
--
--   The point of this lemma is that it isolates the purely structural part of well-posedness: once one-dimensional marginals are known to be unique for every initial law and every starting time, the full finite-dimensional uniqueness follows by conditioning on the past through change of measure.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 4, Section 4, Theorem 4.2, printed p. 184 (stated there for time-homogeneous problems; time-dependent problems are covered via the space-time process, Chapter 4, Section 7 / Chapter 5, printed pp. 290–295).

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz

theorem tid_fdd_unique_of_shifted_one_dim_unique (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 : ∀ (r : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
              (fun z => b (r + z.1, z.2)) ν P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
                  (fun z => b (r + z.1, z.2)) ν Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ (n : ℕ) (t : Fin n → ℝ≥0),
                  Measure.map (fun w i => X (t i) w) P =
                    Measure.map (fun w i => Y (t i) w) Q := by sorry
