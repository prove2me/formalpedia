-- Prove2me | Theorems.hex_30.hex_6b.Thm_Airr_994VCY_OV100_c31_double_zero_rigidity
-- name    : Airr_994VCY.OV100.c31_double_zero_rigidity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:09.138145+00:00
-- url     : https://prove2.me/theorems/306b34e3-d85e-5fa1-8569-e57e2ba0aff9
-- title:
--   C31 double zero rigidity: Double-zero nonnegativity and exact rigidity iff characterization (all 3 SOS terms vanish)
-- statement:
--   Double-zero nonnegativity and exact rigidity iff characterization (all 3 SOS terms vanish).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.c31_double_zero_rigidity` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L405-L425

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.c31_double_zero_rigidity (D12 Q14 Ccross : Int)
    (hD0 : 0 ≤ D12) (hD16 : D12 ≤ 16) (hQ : 0 ≤ Q14) (hC : 0 ≤ Ccross) :
    0 ≤ 24 * Q14 + 36 * Ccross + 3 * (D12 * (16 - D12)) ∧
    (24 * Q14 + 36 * Ccross + 3 * (D12 * (16 - D12)) = 0 ↔
      (D12 = 0 ∧ Q14 = 0 ∧ Ccross = 0) ∨ (D12 = 16 ∧ Q14 = 0 ∧ Ccross = 0)) := by sorry
