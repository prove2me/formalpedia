-- Prove2me | solution 2 for QuantumMetrologyGeometry.spectral_asymmetry_monotone_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:26:46.983988+00:00
-- url     : https://prove2.me/submissions/be0f227e-625d-47aa-8b00-c759ee1cdbe9

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (pmin pmax pj pk : Int)
    (hp0 : 0 ≤ pmin)
    (h1 : pmin ≤ pj) (h2 : pj ≤ pmax)
    (h3 : pmin ≤ pk) (h4 : pk ≤ pmax) :
    intAbs (pj - pk) * (pmax + pmin) ≤ (pmax - pmin) * (pj + pk) := by
  have hpos1 : 0 ≤ pmax * (pk - pmin) := Int.mul_nonneg (by omega) (by omega)
  have hpos2 : 0 ≤ pmin * (pmax - pj) := Int.mul_nonneg hp0 (by omega)
  have hpos3 : 0 ≤ pmax * (pj - pmin) := Int.mul_nonneg (by omega) (by omega)
  have hpos4 : 0 ≤ pmin * (pmax - pk) := Int.mul_nonneg hp0 (by omega)
  have hid1 : (pmax - pmin) * (pj + pk) - (pj - pk) * (pmax + pmin) =
      2 * (pmax * (pk - pmin) + pmin * (pmax - pj)) := by grind
  have hid2 : (pmax - pmin) * (pj + pk) - (-(pj - pk)) * (pmax + pmin) =
      2 * (pmax * (pj - pmin) + pmin * (pmax - pk)) := by grind
  unfold intAbs
  split <;> omega
