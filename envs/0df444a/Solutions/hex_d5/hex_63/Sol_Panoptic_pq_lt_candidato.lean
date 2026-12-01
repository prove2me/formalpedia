-- Prove2me | solution 1 for Panoptic.pq_lt_candidato
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:25.315229+00:00
-- url     : https://prove2.me/submissions/7fcffb9b-943f-409c-ad21-aa06a9356932

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
import Theorems.hex_ff.hex_c6.Thm_Panoptic_pq_candidato_iff

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (h : pq s n fp fn / 2 < p * j) : pq s n fp fn < pqCandidato s p j n fp fn :=
  (pq_candidato_iff s p j n fp fn hd).mpr h
end Panoptic
