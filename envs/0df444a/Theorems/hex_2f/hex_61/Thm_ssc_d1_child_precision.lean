-- Prove2me | Theorems.hex_2f.hex_61.Thm_ssc_d1_child_precision
-- name    : ssc_d1_child_precision
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:34.469322+00:00
-- url     : https://prove2.me/theorems/2f618e44-01e6-596a-913c-8d00338c1c89
-- title:
--   Uniform precision estimate for every active child
-- statement:
--   For fixed C, sufficiently large logarithmic size and geometrically shrinking edges along an active path, the actual child precision times its phase width is at most 41 times the edge count and tile-size factor.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, quantitative child-precision estimate. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_3a.hex_a0.Def_SscPrecisionPath

theorem ssc_d1_child_precision (C : ℕ) (hC : 0<C) :
    ∃ L₀ : ℕ, ∀ (s L seed d : ℕ) (M : ℕ → ℕ) (t : ∀ j, Ssc.D1.Grid (Ssc.D1.packetLogSize L j)),
      L₀≤L → L^2≤s → seed≤C*s →
      (∀ j≤d, Ssc.D1.leafThreshold s L<M j ∧ M j*8^j≤C*s) →
      Ssc.D1.gridLevel (t d)<Ssc.D1.phaseWidth L d →
      Ssc.D1.phaseWidth L d * Ssc.D1.pathPrecision L seed M t (d+1) ≤
        41*M d*2^(Ssc.D1.packetLogSize L d-Ssc.D1.gridLevel (t d)) := by sorry
