-- Prove2me | solution 1 for YM227.add_le_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:22:15.989924+00:00
-- url     : https://prove2.me/submissions/7ce53e6e-d3df-4ec0-8d77-e23cfd3491d5

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  Nat.add_le_add h1 h2
