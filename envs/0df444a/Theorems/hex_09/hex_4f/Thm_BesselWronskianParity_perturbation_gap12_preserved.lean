-- Prove2me | Theorems.hex_09.hex_4f.Thm_BesselWronskianParity_perturbation_gap12_preserved
-- name    : BesselWronskianParity.perturbation_gap12_preserved
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:56:56.184475+00:00
-- url     : https://prove2.me/theorems/094ffc45-a002-5b46-886e-b1880a41d514
-- title:
--   Perturbation gap12 preserved: Gap 1-2 preservation (cleared by B1 * B2 > 0):
-- statement:
--   Gap 1-2 preservation (cleared by B1 * B2 > 0):
--       If |h| * 2 * (2 * B2 + B1) < D12 * B1 * B2 (which is |h| < D12 / (2*(2/B1 + 1/B2))),
--       then D12 * B1 * B2 + h * (B1 - 2 * B2) > (1/2) * D12 * B1 * B2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.perturbation_gap12_preserved` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L290-L307

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.perturbation_gap12_preserved
    (B1 B2 D12 h : Int)
    (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hh_lo : -(D12 * B1 * B2) < 2 * h * (2 * B2 + B1))
    (hh_hi : 2 * h * (2 * B2 + B1) < D12 * B1 * B2) :
    D12 * B1 * B2 < 2 * (D12 * B1 * B2 + h * (B1 - 2 * B2)) := by sorry
