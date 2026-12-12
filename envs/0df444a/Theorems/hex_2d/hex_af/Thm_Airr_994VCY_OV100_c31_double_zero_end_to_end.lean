-- Prove2me | Theorems.hex_2d.hex_af.Thm_Airr_994VCY_OV100_c31_double_zero_end_to_end
-- name    : Airr_994VCY.OV100.c31_double_zero_end_to_end
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:23:38.884786+00:00
-- url     : https://prove2.me/theorems/2dafd872-5272-5842-ac4e-ac937a5d20cc
-- title:
--   C31 double zero end to end: End-to-end composed Theorem 3.2: composes the Bloch polynomial reduction, double-zero
-- statement:
--   End-to-end composed Theorem 3.2: composes the Bloch polynomial reduction, double-zero
--       SOS factorization, and full iff rigidity characterization into ONE single theorem.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.c31_double_zero_end_to_end` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L427-L446

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.c31_double_zero_end_to_end (D12 D14 trQ2 sQs Q14 Ccross : Int)
    (hD14 : D14 = D12 * D12)
    (hD0 : 0 ≤ D12) (hD16 : D12 ≤ 16) (hQ : 0 ≤ Q14) (hC : 0 ≤ Ccross)
    (hQ14 : 24 * Q14 = 24 * trQ2 - 12 * sQs + D14)
    (hCr : 3 * Ccross = 8 * D12 - 3 * sQs) :
    let diff48 :=
      12 * ((16 - D12) * (8 + D12)) -
      4 * (264 - 12 * D12 - (8 - 16 * D12 + 3 * D14 + 6 * trQ2 - 12 * sQs)) -
      2 * ((16 - D12) * (16 - D12))
    0 ≤ diff48 ∧
    (diff48 = 0 ↔ (D12 = 0 ∧ Q14 = 0 ∧ Ccross = 0) ∨ (D12 = 16 ∧ Q14 = 0 ∧ Ccross = 0)) := by sorry
