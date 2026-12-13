-- Prove2me | Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
-- name    : RefractedLevy2010.Bridges.classicalScaleGlobalShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:11:37.203516+00:00
-- url     : https://prove2.me/theorems/1124bdfb-c2b1-542e-b3de-64dab686682b
-- title:
--   Global measurability and monotonicity of a scale
-- statement:
--   Extend the positive-half-line scale by zero below the origin.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set
noncomputable section

theorem RefractedLevy2010.Bridges.classicalScaleGlobalShape (W : ℝ → ℝ) (h0 : ∀ x < 0, W x = 0) (hN : ∀ x ≥ 0, 0 ≤ W x)
    (hC : ContinuousOn W (Ici 0)) (hM : MonotoneOn W (Ici 0)) :
    Measurable W ∧ Monotone W ∧ ∀ x, 0 ≤ W x  := by sorry
