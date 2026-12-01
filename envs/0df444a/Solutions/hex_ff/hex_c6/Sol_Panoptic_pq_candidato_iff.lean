-- Prove2me | solution 1 for Panoptic.pq_candidato_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:02:31.528998+00:00
-- url     : https://prove2.me/submissions/5ff56af5-26f5-42d5-9b1f-90be77cb5a36

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
import Theorems.hex_f4.hex_20.Thm_Panoptic_pq_def


set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn) :
    pq s n fp fn < pqCandidato s p j n fp fn ↔ pq s n fp fn / 2 < p * j := by
  have hd2 : (0 : ℝ) < den n fp fn + 1 / 2 := by linarith
  unfold pqCandidato
  rw [pq_def, div_lt_div_iff₀ hd hd2, div_div,
      div_lt_iff₀ (by positivity : (0:ℝ) < den n fp fn * 2)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
end Panoptic
