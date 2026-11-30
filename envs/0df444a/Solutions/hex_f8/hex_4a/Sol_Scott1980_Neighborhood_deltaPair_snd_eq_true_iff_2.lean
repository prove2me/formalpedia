-- Prove2me | solution 2 for Scott1980.Neighborhood.deltaPair_snd_eq_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:58:34.24145+00:00
-- url     : https://prove2.me/submissions/f1b3dfd3-cbcf-435a-95c9-3bfca906b325

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
import Mathlib.Tactic

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718
theorem _root_.solution (k i : ℕ) : (deltaPair k i).2 = true ↔ (k / 4 ^ i / 2) % 2 = 1  := by
  intros
  simp [deltaPair]
  done

