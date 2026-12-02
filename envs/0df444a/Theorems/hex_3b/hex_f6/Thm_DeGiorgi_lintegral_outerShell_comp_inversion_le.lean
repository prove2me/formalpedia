-- Prove2me | Theorems.hex_3b.hex_f6.Thm_DeGiorgi_lintegral_outerShell_comp_inversion_le
-- name    : DeGiorgi.lintegral_outerShell_comp_inversion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:05:15.578282+00:00
-- url     : https://prove2.me/theorems/3bf603d9-448b-5727-aaee-42a46edaa406
-- title:
--   De Giorgi: lintegral outer Shell comp inversion le
-- statement:
--   The De Giorgi construction uses the lintegral outer Shell comp inversion le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L211-L268
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L211-L268

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.lintegral_outerShell_comp_inversion_le
    (Φ : E → ℝ≥0∞) :
    ∫⁻ y in unitBallOuterShell (d := d),
        Φ (EuclideanGeometry.inversion (0 : E) 1 y) ∂volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
        ∫⁻ x in unitBallInnerShell (d := d), Φ x ∂volume := by sorry
