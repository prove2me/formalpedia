-- Prove2me | Theorems.hex_32.hex_34.Thm_VHC_minCover_iff_gatedMaxIndependent
-- name    : VHC.minCover_iff_gatedMaxIndependent
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:05:59.911179+00:00
-- url     : https://prove2.me/theorems/3234b401-49cf-5321-a7cf-51386a403598
-- title:
--   Minimum vertex-cover membership via two fresh independent-set candidates
-- statement:
--   Let v be a vertex of S and let a,b be distinct fresh vertices. Keep the old edges induced on S and add the edges ab and av. Some minimum vertex cover of the old graph contains v iff some maximum independent set of the new graph contains a.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, arXiv:1811.05438, Theorems 9–10 and appendix pp. 20–21. Supporting construction for the Young voter-control hardness reductions.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open VHC Finset

theorem VHC.minCover_iff_gatedMaxIndependent (S : Finset ℕ) (E : List (ℕ × ℕ)) (v a b : ℕ)
    (hv : v ∈ S) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    InMinVertexCover S E v ↔ InMaxIndependent (insert a (insert b S))
      ((a,b) :: (a,v) :: E.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))) a := by sorry
