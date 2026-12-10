-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.equiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:17:36.975709+00:00
-- url     : https://prove2.me/submissions/a7e13f48-15f1-466e-9d3e-085e1e9f4403

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {x y : RatQ} (h : x ≈ y) : y ≈ x := h.symm
