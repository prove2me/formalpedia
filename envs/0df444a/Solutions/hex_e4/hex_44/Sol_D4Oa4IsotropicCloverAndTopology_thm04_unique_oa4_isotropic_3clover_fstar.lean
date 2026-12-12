-- Prove2me | solution 1 for D4Oa4IsotropicCloverAndTopology.thm04_unique_oa4_isotropic_3clover_fstar
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:40:06.7742+00:00
-- url     : https://prove2.me/submissions/4b022a19-d09e-446d-a033-c6464a351c39

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F
import Theorems.hex_ae.hex_61.Thm_D4Oa4IsotropicCloverAndTopology_thm03_exact_ok4_rh60_over_k3_proportionality

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem solution :
    checkThm03And04 = true ∧
    (∀ wk ws wr : Int,
      wk + ws + wr = 15 →
      5 * wk + 8 * ws + 11 * wr = 0 →
      7 * wk - 8 * ws + 37 * wr = 0 →
      wk = 32 ∧ ws = -9 ∧ wr = -8) := by
  refine ⟨thm03_exact_ok4_rh60_over_k3_proportionality, ?_⟩
  intro wk ws wr h1 h2 h3
  omega
