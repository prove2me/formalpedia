-- Prove2me | Theorems.hex_13.hex_16.Thm_DeGiorgi_john_nirenberg_iteration_decay_iterate
-- name    : DeGiorgi.john_nirenberg_iteration_decay_iterate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:11:42.535311+00:00
-- url     : https://prove2.me/theorems/13165456-ddcd-5a1c-be43-db2c452fb596
-- title:
--   De Giorgi: john nirenberg iteration decay iterate
-- statement:
--   Iterating one-step level-set decay gives a geometric bound.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L103-L126
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L103-L126

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.john_nirenberg_iteration_decay_iterate
    {E_lam : ℝ → Set E} {A : ℝ} (hA : 0 < A) {θ : ℝ}
    (h_decay : ∀ lam : ℝ, 0 < lam → volume (E_lam (lam + A)) ≤ ENNReal.ofReal θ * volume (E_lam lam))
    (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    volume (E_lam (lam + n * A)) ≤ ENNReal.ofReal θ ^ n * volume (E_lam lam) := by sorry
