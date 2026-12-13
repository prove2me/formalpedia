-- Prove2me | Theorems.hex_22.hex_b0.Thm_KLP2012_Bridges_causalDerivativeLocallyIntegrable
-- name    : KLP2012.Bridges.causalDerivativeLocallyIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:43:59.332392+00:00
-- url     : https://prove2.me/theorems/22b0b6f7-43b7-5710-890e-e25394ebff00
-- title:
--   Locally integrable causal weights admit differentiation against a Lipschitz zero-extended profile
-- statement:
--   Locally integrable causal weights admit differentiation against a Lipschitz zero-extended profile.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section

theorem KLP2012.Bridges.causalDerivativeLocallyIntegrable (K G D : ℝ → ℝ) (hKm : Measurable K) (hKn : ∀ x,0≤K x)
    (hKi : ∀ R≥0,IntegrableOn K (Ioc 0 R)) (hGm : Measurable G) (hDm : Measurable D)
    (h0 : ∀ y≤0,G y=0) (hD0 : ∀ y<0,D y=0)
    (hLip : ∀ t>0,∃ C : ℝ≥0,LipschitzOnWith C G (Iic t))
    (hD : ∀ t>0,HasDerivAt G (D t) t) (x : ℝ) :
    HasDerivAt (fun a=>∫ y in Ioi (0:ℝ), K y*G (a-y))
      (∫ y in Ioi (0:ℝ),K y*D (x-y)) x  := by sorry
