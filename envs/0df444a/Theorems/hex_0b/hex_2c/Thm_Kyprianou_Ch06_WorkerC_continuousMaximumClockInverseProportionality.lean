-- Prove2me | Theorems.hex_0b.hex_2c.Thm_Kyprianou_Ch06_WorkerC_continuousMaximumClockInverseProportionality
-- name    : Kyprianou.Ch06.WorkerC.continuousMaximumClockInverseProportionality
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-29T20:42:50.321712+00:00
-- url     : https://prove2.me/theorems/0b2c6845-54f9-5de1-86b4-71012327ecc9
-- title:
--   A second maximum clock read along the inverse of the first is proportional to the level
-- statement:
--   Let $X$ be a real-valued Levy process on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$, equipped with a complete right-continuous filtration $(\mathcal{F}_t)$, and assume that $0$ is regular for $[0, \infty)$ in the sense that $X$ started at $0$ enters $[0,\infty)$ immediately. Let $L$ and $L'$ be two continuous local times at the maximum of $X$ in the sense of Definition 6.1: continuous, nondecreasing, adapted processes starting at $0$ whose Stieltjes measures are supported exactly on the closure of the maximum-contact times $\{t : X_t = \sup_{u \le t} X_u\}$, which are not identically zero, and which satisfy the stopping-time regeneration law at contact times. For a level $s \ge 0$, write $\tau_s(\omega) = \inf\{t \ge 0 : L_t(\omega) > s\}$ for the inverse local time (ladder epoch) of $L$. The theorem asserts that the two clocks are already proportional when read along the inverse of the first: there is a deterministic constant $c \in \mathbb{R}_{\ge 0}$ with $0 < c$ such that
--
--   $$L'_{\tau_s(\omega)}(\omega) = c \cdot s \qquad \text{for a.e. } \omega, \text{ every } s \ge 0 \text{ with } \tau_s(\omega) < \infty.$$
--
--   This is the inverse-clock form of the uniqueness of local time at the maximum (Theorem 6.7): the two inverse processes are subordinators sharing the same excursion jumps, so their Levy data are proportional with ratio $c$, and the proportionality is exact at inverse times, not merely asymptotic. Together with the pathwise extension from inverse times to all times, it yields $L'_t = c \cdot L_t$ for all $t$ almost surely.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 6, Theorem 6.7 (uniqueness of the local time at the maximum)

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousMaximumClockInverseProportionality
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsRegularFor P X 0 (Set.Ici 0) →
    ∀ L L' : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X L →
      IsContinuousLocalTimeAtMaximum P F X L' →
      ∃ c : NNReal, 0 < c ∧
        ∀ᵐ omega ∂P, ∀ s : NNReal,
          (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < L t omega}) : WithTop NNReal) ≠ ⊤ →
          L' (WithTop.untopD 0 (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < L t omega}))) omega = c * s := by
  sorry
