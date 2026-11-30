-- Prove2me | Theorems.hex_46.hex_ad.Thm_realDiff_of_complexDiff
-- name    : realDiff_of_complexDiff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-07-29T15:39:06.462895+00:00
-- url     : https://prove2.me/theorems/46ad0238-0909-4000-ae4a-c7e2ab974cc2
-- title:
--   Complex differentiability implies continuity along a vertical line
-- statement:
--   Let $f : \mathbb{C} \to \mathbb{C}$ and let $s \in \mathbb{C}$ be a point at which $f$ is complex differentiable. Consider the restriction of $f$ to the vertical line through $s$, parametrized by the real variable $x$:
--
--   $$x \longmapsto f(\operatorname{Re}(s) + x\, i).$$
--
--   Then this real-parametrized function is continuous at $x = \operatorname{Im}(s)$ (the parameter value corresponding to the point $s$ itself).
--
--   This is a simple but frequently used bridge between complex-analytic hypotheses and the real-variable integration theory on vertical lines: contour integrals in the PNT+ development (e.g. the vertical integrals appearing in Perron/Mellin inversion) are Bochner integrals over $t \in \mathbb{R}$ of $f(\sigma + ti)$, and continuity of the integrand at individual points is deduced from complex differentiability of $f$ via this lemma.
-- source:
--   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/f55e85551ac10e96d98262a354cfcaac2825f2da/PrimeNumberTheoremAnd/MediumPNT.lean#L730-L734

import Mathlib.Algebra.Group.Support
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Batteries.Tactic.Lemma
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombinationPrime
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Definitions.hex_ac.hex_21.Def_EulerMaclaurin_defs
import Definitions.hex_90.hex_11.Def_Fourier_defs
import Definitions.hex_7c.hex_4f.Def_MediumPNT_defs
import Definitions.hex_28.hex_f5.Def_MellinCalculus_defs
import Definitions.hex_f0.hex_41.Def_Rectangle_defs
import Definitions.hex_94.hex_e3.Def_ResidueCalcOnRectangles_defs
import Definitions.hex_23.hex_45.Def_ZetaBounds_defs

set_option lang.lemmaCmd true

open Set Function Filter Complex Real

open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev

local notation (name := mellintransform2) "𝓜" => mellin

local notation "Λ" => vonMangoldt

local notation "ζ" => riemannZeta

local notation "ζ'" => deriv ζ

open Chebyshev

open ComplexConjugate

open MeasureTheory

-- TODO: add to mathlib
attribute [fun_prop] Continuous.const_cpow

theorem realDiff_of_complexDiff {f : ℂ → ℂ} (s : ℂ) (hf : DifferentiableAt ℂ f s) :
    ContinuousAt (fun (x : ℝ) ↦ f (s.re + x * I)) s.im := by sorry
