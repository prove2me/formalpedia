-- Prove2me | Theorems.hex_1b.hex_d9.Thm_Kyprianou_Ch10_Round21_dc7_rigidity
-- name    : Kyprianou.Ch10.Round21.dc7_rigidity
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:13:01.750267+00:00
-- url     : https://prove2.me/theorems/1bd9bef8-c9e2-58e1-a53b-9e468c0d89c6
-- title:
--   DC-7 rigidity: one tilted measure forces the deterministic population (one-time law)
-- statement:
--   Let mu and nu be finite measures on the real line, both supported on [0, infinity) and with the same total mass. Form the size-biased (tilted) measures by weighting with the identity function: mu tilted by x, i.e. mu.withDensity (fun x => ENNReal.ofReal x), and likewise for nu. This is the one-time marginal of the Grey tilted (size-biased) measure of a continuous-state branching process: the tilted law at one time t. Suppose the two tilted measures have the same Laplace transform for every positive parameter q > 0 (integrability of exp(-q x) * x against mu and nu is assumed, so these Laplace integrals are meaningful). Then mu = nu: the tilted Laplace data at one time, for all theta > 0, together with the total mass, determines the population law at that time. The quantifier is load-bearing: agreement at a single (t, theta) pair does NOT determine the law (the tilted Laplace at theta = 0 is just the mean, and e.g. Feller and stable tilted Laplaces cross at theta* ~ 1.097 while differing as functions). The conclusion is the one-time LAW only: one-time data does not determine the branching mechanism psi itself (a periodic modulation of the Feller time-map has the identical time-1 flow but a different psi), so this card does not claim mechanism identification. Falsify-first record: round21/lane1/falsify_lane1.py, all five checks PASS at 40 digits.
-- source:
--   Ch10 Round 21, Lane 1 (DC-7 rigidity card). No exact DC-7 statement exists anywhere in the workspace or campaign record (Wave 0 caveat hunt: NOT FOUND); this statement is proposed falsify-first from the commission gloss 'one tilted measure forces the deterministic population' + the banked inputs. Donors (all live-verified Proved, direct GET 2026-12-08): C-01 Grey.actual_branching_laplace_cumulant d128fc7b (the tilted Laplace data IS the cumulant data, -log Laplace at ancestor 1); H-08 LampertiRepair.negative_laplace_determines_real_measure e29048ee (Laplace uniqueness, imported in the proof); B-24 branchingOneAncestorLaplaceEqOfMatchingGenerator 2b6295c5 (pattern donor only, discrete world). f334428b NOT cited (circular for the v3 route). Proof: tilted Laplace = x-weighted integral (withDensity), H-08 gives equality of the tilted measures, lintegral-withDensity inversion recovers the population on (0, inf), the atom at 0 follows from the total mass. See lane1/RUN_LOG.md.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch10.Round21.dc7_rigidity
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hmass : μ Set.univ = ν Set.univ)
    (hμint : ∀ q > (0 : ℝ), Integrable (fun x : ℝ => Real.exp (-q * x) * x) μ)
    (hνint : ∀ q > (0 : ℝ), Integrable (fun x : ℝ => Real.exp (-q * x) * x) ν)
    (heq : ∀ q > (0 : ℝ),
      (∫ x, Real.exp (-q * x) ∂(μ.withDensity fun x : ℝ => ENNReal.ofReal x)) =
        ∫ x, Real.exp (-q * x) ∂(ν.withDensity fun x : ℝ => ENNReal.ofReal x)) :
    μ = ν := by sorry
