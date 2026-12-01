-- Prove2me | solution 1 for Panoptic.umbral_equilibrio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:29.600138+00:00
-- url     : https://prove2.me/submissions/80dd9ee6-95ff-48b6-84d7-1e37bd497c99

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
import Theorems.hex_ff.hex_c6.Thm_Panoptic_pq_candidato_iff

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (hj : 0 < j) :
    pq s n fp fn < pqCandidato s p j n fp fn ↔ pq s n fp fn / (2 * j) < p := by
  rw [pq_candidato_iff s p j n fp fn hd,
      div_lt_iff₀ (by norm_num : (0:ℝ) < 2),
      div_lt_iff₀ (by positivity : (0:ℝ) < 2 * j)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
end Panoptic
