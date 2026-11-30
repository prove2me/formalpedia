-- Prove2me | Theorems.hex_1b.hex_6e.Thm_Nat_self_div_floor_bound
-- name    : Nat.self_div_floor_bound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-07-29T15:04:30.319534+00:00
-- url     : https://prove2.me/theorems/1b6e2dc0-5c1e-4833-b85e-d2bf0155e9b5
-- title:
--   For $|t|\ge 1$, the ratio $|t|/\lfloor|t|\rfloor$ lies in $[1,2]$
-- statement:
--   Let $t\in\mathbb{R}$ with $|t|\ge 1$, and let $N=\lfloor|t|\rfloor$ be the natural-number floor of $|t|$. Then
--
--   $$1 \;\le\; \frac{|t|}{N} \;\le\; 2.$$
--
--   Indeed $N\le |t|$ gives the lower bound, and since $N\ge 1$ and $|t| < N+1 \le 2N$, the upper bound follows.
--
--   This elementary bookkeeping lemma is used in the zeta-function estimates of the development, where sums over integers up to $|t|$ are compared with quantities depending continuously on $|t|$: replacing $|t|$ by its floor $N$ costs at most a bounded factor, which is harmless inside logarithmic and polynomial bounds such as the $(\log|t|)^9$ estimates for $\zeta$ and $\zeta'/\zeta$.
-- source:
--   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/f55e85551ac10e96d98262a354cfcaac2825f2da/PrimeNumberTheoremAnd/ZetaBounds.lean#L1322-L1331

import Batteries.Tactic.Lemma
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombinationPrime
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Definitions.hex_ac.hex_21.Def_EulerMaclaurin_defs
import Definitions.hex_90.hex_11.Def_Fourier_defs
import Definitions.hex_f0.hex_41.Def_Rectangle_defs
import Definitions.hex_94.hex_e3.Def_ResidueCalcOnRectangles_defs
import Definitions.hex_23.hex_45.Def_ZetaBounds_defs

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics

local notation (name := riemannzeta) "ζ" => riemannZeta
local notation (name := derivriemannzeta) "ζ'" => deriv riemannZeta

-- Main theorem: if functions agree on a punctured set, their derivatives agree there too

/- New two theorems to be proven -/

-- Alternative cleaner proof using more direct approach

/- The set should be open so that f'(p) = O(1) for all p ∈ U -/

/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/
local notation (name := riemannzeta0) "ζ₀" => riemannZeta0

theorem Nat.self_div_floor_bound {t : ℝ} (t_ge : 1 ≤ |t|) : let N := ⌊|t|⌋₊;
    (|t| / N) ∈ Icc 1 2 := by sorry
