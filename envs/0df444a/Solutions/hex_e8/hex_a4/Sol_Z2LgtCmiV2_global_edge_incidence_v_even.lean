-- Prove2me | solution 1 for Z2LgtCmiV2.global_edge_incidence_v_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:10:13.849938+00:00
-- url     : https://prove2.me/submissions/d460a51d-4e8e-473e-ba6e-8385411bf4f5

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution (_nx _ny ex ey : Nat)
    (_hex : ex ≤ _nx) (_hey : ey < _ny) :
    starHitsV ex ey ex ey + starHitsV ex (ey + 1) ex ey = 2 := by
  unfold starHitsV
  simp
