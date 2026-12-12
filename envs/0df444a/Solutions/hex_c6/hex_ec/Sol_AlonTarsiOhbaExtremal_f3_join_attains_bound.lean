-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.f3_join_attains_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:53:16.839696+00:00
-- url     : https://prove2.me/submissions/52b89bf9-ad2f-4f48-9a2d-b52c915e7587

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_a3.hex_cd.Thm_AlonTarsiOhbaExtremal_extremal_formula_eq_bipartite

open AlonTarsiOhbaExtremal

theorem solution (n : Nat) (hn : 6 ≤ n) :
    (((n - 1 + 1) / 2 - 1) * ((n - 1) / 2 - 1)) / 2 - 1 = ((n - 3) * (n - 3)) / 8 - 1 := by
  have h := extremal_formula_eq_bipartite (n - 1) (by omega)
  have hsub : n - 1 - 2 = n - 3 := by omega
  rw [hsub] at h
  rw [← h]
