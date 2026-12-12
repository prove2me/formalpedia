-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_G_case2c_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:07:53.305743+00:00
-- url     : https://prove2.me/submissions/dd644fce-2473-4afd-9459-56934e66738b

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_3c.hex_6d.Thm_StabilizerExtentGeometry_strange_G_scale_k
import Theorems.hex_9f.hex_54.Thm_StabilizerExtentGeometry_strange_G_scale_k_minus_2

open StabilizerExtentGeometry

theorem solution (n k : Nat) (hn : 2 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * (n - 1)) :
    G_strange (n - 1) k + 3 * G_strange (n - 1) (k - 2) = G_strange n k := by
  have h1 := strange_G_scale_k n k (by omega) hk2
  have h2 := strange_G_scale_k_minus_2 n k (by omega) hk1 (by omega)
  omega
