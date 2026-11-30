-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_11_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:07.730148+00:00
-- url     : https://prove2.me/submissions/56700b8b-be26-4a9f-8c2e-d5ee590023da

import Mathlib

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (NI x y muH muHat : Ω → ℝ) (muG Ustar ε : ℝ)
    (hx : MeasureTheory.Integrable x P) (hy : MeasureTheory.Integrable y P)
    (hH : MeasureTheory.Integrable muH P) (hHat : MeasureTheory.Integrable muHat P)
    (hNI : ∀ ω, NI ω = x ω + y ω)
    (hcover : ∀ ω, muH ω ≤ muG - x ω)
    (hstep : ∫ ω, muHat ω ∂P ≤ ∫ ω, muH ω ∂P + ε * Ustar / 16)
    (hyx : ∫ ω, y ω ∂P ≤ ∫ ω, x ω ∂P) :
    ∫ ω, (NI ω + 2 * muHat ω) ∂P ≤ 2 * muG + ε * Ustar / 8 := by
  have hNIeq : NI = fun ω => x ω + y ω := funext hNI
  have hNIi : Integrable NI P := by rw [hNIeq]; exact hx.add hy
  have e1 : ∫ ω, (NI ω + 2 * muHat ω) ∂P = ∫ ω, x ω ∂P + ∫ ω, y ω ∂P + 2 * ∫ ω, muHat ω ∂P := by
    rw [integral_add hNIi (hHat.const_mul 2), integral_const_mul, hNIeq, integral_add hx hy]
  have hcov : ∫ ω, muH ω ∂P ≤ muG - ∫ ω, x ω ∂P := by
    have := integral_mono (f := muH) (g := fun ω => muG - x ω) hH ((integrable_const muG).sub hx) hcover
    rwa [integral_sub (integrable_const muG) hx, integral_const, probReal_univ, one_smul] at this
  rw [e1]
  linarith
