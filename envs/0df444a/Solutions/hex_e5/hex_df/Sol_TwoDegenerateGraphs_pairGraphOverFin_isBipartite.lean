-- Prove2me | solution 1 for TwoDegenerateGraphs.pairGraphOverFin_isBipartite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:06.124263+00:00
-- url     : https://prove2.me/submissions/d75887e7-87d7-448d-9ef0-528690fb275f

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
import Theorems.hex_c5.hex_fa.Thm_TwoDegenerateGraphs_isBipartite_of_iso
import Theorems.hex_ef.hex_dc.Thm_TwoDegenerateGraphs_pairGraph_isBipartite

set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology
namespace TwoDegenerateGraphs
theorem _root_.solution (baseSize depth : ℕ) :
    (pairGraphOverFin baseSize depth).IsBipartite :=
  isBipartite_of_iso (pairGraphOverFinIso baseSize depth)
    (pairGraph_isBipartite baseSize depth)
end TwoDegenerateGraphs
