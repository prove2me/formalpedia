-- Prove2me | solution 1 for WoodallTropicalFarkas.universal_chain_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:54:50.900344+00:00
-- url     : https://prove2.me/submissions/53eb6a40-ad8d-4647-8110-10ad77ee8a62

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (phi rho : Int) :
    (6 * phi >= 6 - 2 * rho -> rho <= 5 -> phi >= 0) /\
    (8 * phi >= 8 - 6 * rho -> rho <= 1 -> phi >= 1) /\
    (10 * phi >= 10 - 12 * rho -> rho = 3 -> 10 * phi >= -26) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hr; omega
  · intro h hr; omega
  · intro h hr; omega
