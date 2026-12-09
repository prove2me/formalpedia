-- Prove2me | Theorems.hex_1f.hex_da.Thm_Noba2021_Bridges_bvInteriorDensityCorrection
-- name    : Noba2021.Bridges.bvInteriorDensityCorrection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:28:17.792113+00:00
-- url     : https://prove2.me/theorems/1fda5e39-e8e8-5080-815a-0dc7a68a46e1
-- title:
--   Pointwise bounded-variation interior equation from its almost-everywhere version
-- statement:
--   If effective drift vanishes, use continuity of the jump term; otherwise replace the interior density by the continuous generator quotient, preserving the original density, bounds and outside slope.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Theorems.hex_22.hex_cc.Thm_Noba2021_Bridges_localDensityCorrection
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.bvInteriorDensityCorrection {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (d e : ℝ → ℝ) (a q β : ℝ)
    (hβ : 1≤β) (hC : Cline1 w d) (hd : ∀ x>0, 1≤d x ∧ d x≤β)
    (ha : ∀ x≥a, d x=1)
    (hAE : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), generator M w d e x-q*w x=0) :
    ∃ D : ℝ → ℝ, Cline1 w D ∧ (∀ x>0, 1≤D x ∧ D x≤β) ∧ (∀ x≥a, D x=1) ∧
      ∀ x∈Ioo (0:ℝ) a, generator M w D e x-q*w x=0 := by sorry
