-- Prove2me | solution 2 for ProjectiveCayleyBacharachRicci.canonical_edge_involution_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:03:43.463843+00:00
-- url     : https://prove2.me/submissions/19d2c47d-c7ce-4ce7-8331-388514f015bb

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (ji jj : Int) :
    jj * jj = ji * ji ↔ (jj - ji) * (jj + ji) = 0 := by
  have h : (jj - ji) * (jj + ji) = jj * jj - ji * ji := by grind
  rw [h]
  omega
