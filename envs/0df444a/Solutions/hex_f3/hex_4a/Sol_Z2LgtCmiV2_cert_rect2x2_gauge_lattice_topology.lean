-- Prove2me | solution 1 for Z2LgtCmiV2.cert_rect2x2_gauge_lattice_topology
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:10:59.010298+00:00
-- url     : https://prove2.me/submissions/bf8bf377-b288-4687-9b33-5e472e0b008f

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution :
    checkAllRectStarPlaqEven 2 2 = true ∧
    checkAllRectEdgesDeg2 2 2 = true ∧
    ((2 * (2 + 1) + (2 + 1) * 2) + 1 = (2 + 1) * (2 + 1) + 2 * 2) := by
  decide
