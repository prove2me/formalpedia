-- Prove2me | solution 2 for FermionicKyFanMultigraph.isotropic_d3_witness_p_086
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:43:37.227603+00:00
-- url     : https://prove2.me/submissions/8aea8131-5e1d-4bff-b710-003962cee51a

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution :
    (16 * 43 - 7 * 50) * (16 * 43 - 7 * 50) > 45 * (50 * 50) := by
  decide
