-- Prove2me | Theorems.hex_43.hex_4f.Thm_Kyprianou_Ch06_WorkerC_maximumClockProportionalityFromInverse
-- name    : Kyprianou.Ch06.WorkerC.maximumClockProportionalityFromInverse
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-29T20:43:06.196137+00:00
-- url     : https://prove2.me/theorems/434f6ee9-9ebf-4832-9f45-f0153abffbb8
-- title:
--   Proportionality along the inverse clock extends to all times
-- statement:
--   This is a deterministic pathwise lemma about two candidate local-time paths. Fix a path $X : \mathbb{R}_{\ge 0} \to \mathbb{R}$ (the coordinate path of a process at a fixed $\omega$) and two functions $g, g' : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ that are continuous and nondecreasing, vanish at $0$, and whose Stieltjes measures are both supported exactly on the closure of the maximum-contact set $\{t : X_t = \sup_{u \le t} X_u\}$. For a level $s \ge 0$, let $\tau_s = \inf\{t \ge 0 : g(t) > s\}$ be the inverse of $g$. The lemma asserts that if, for some constant $c \in \mathbb{R}_{\ge 0}$, the second path read along the inverse of the first is exactly linear in the level,
--
--   $$g'(\tau_s) = c \cdot s \qquad \text{for every } s \ge 0 \text{ with } \tau_s < \infty,$$
--
--   then the two paths are proportional at all times: $g'(t) = c \cdot g(t)$ for every $t \ge 0$. Monotonicity gives both inequalities whenever $g$ exceeds the level $g(t)$ somewhere later; the remaining case, where $g$ has already attained its supremum at time $t$, is closed by the shared support: on any interval where $g$ is constant, $g'$ is constant as well, because neither Stieltjes measure charges the complement of the contact closure. This is the extension step in the uniqueness of local time at the maximum (Kyprianou, Theorem 6.7), isolated as pure real analysis with no probability.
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

theorem Kyprianou.Ch06.WorkerC.maximumClockProportionalityFromInverse
    {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real) (omega : Omega)
    (g g' : NNReal → NNReal)
    (hgcont : Continuous g) (hgmono : Monotone g) (hg0 : g 0 = 0)
    (hgsupp : HasLocalTimeSupportAtMaximum X (fun t _ => g t) omega)
    (hg'cont : Continuous g') (hg'mono : Monotone g') (hg'0 : g' 0 = 0)
    (hg'supp : HasLocalTimeSupportAtMaximum X (fun t _ => g' t) omega)
    (c : NNReal)
    (hinv : ∀ s : NNReal,
      (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}) : WithTop NNReal) ≠ ⊤ →
      g' (WithTop.untopD 0 (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}))) = c * s) :
    ∀ t : NNReal, g' t = c * g t := by
  sorry
