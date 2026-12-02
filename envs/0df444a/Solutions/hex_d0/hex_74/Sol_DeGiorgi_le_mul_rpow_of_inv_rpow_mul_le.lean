-- Prove2me | solution 1 for DeGiorgi.le_mul_rpow_of_inv_rpow_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:55.991489+00:00
-- url     : https://prove2.me/submissions/a66345ec-afbe-4cb9-b5b2-c6404df89240

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {a C r α : ℝ} (hr : 0 < r)
    (h : r⁻¹ ^ α * a ≤ C) :
    a ≤ C * r ^ α := by
  have hrpow_nonneg : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
  have hrpow_ne : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have h' := mul_le_mul_of_nonneg_left h hrpow_nonneg
  calc
    a = (r ^ α * (r⁻¹ ^ α)) * a := by
      rw [Real.inv_rpow hr.le, mul_inv_cancel₀ hrpow_ne, one_mul]
    _ = r ^ α * (r⁻¹ ^ α * a) := by ring
    _ ≤ r ^ α * C := h'
    _ = C * r ^ α := by ring
end DeGiorgi
