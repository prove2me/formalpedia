-- Prove2me | solution 1 for DeGiorgi.volume_real_le_to_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:15:44.501225+00:00
-- url     : https://prove2.me/submissions/b344a406-8cad-43b6-8a9d-99dfa9ce8e5d

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution {s t : Set E}
    (hs_fin : volume s ≠ ⊤) (ht_fin : volume t ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (h : volume.real s ≤ θ * volume.real t) :
    volume s ≤ ENNReal.ofReal θ * volume t := by
  rw [measureReal_def, measureReal_def] at h
  rwa [← ENNReal.toReal_le_toReal hs_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht_fin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ]
end DeGiorgi
