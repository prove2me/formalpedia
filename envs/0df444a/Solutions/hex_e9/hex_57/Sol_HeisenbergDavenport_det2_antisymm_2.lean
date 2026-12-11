-- Prove2me | solution 2 for HeisenbergDavenport.det2_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:03:33.617844+00:00
-- url     : https://prove2.me/submissions/d1f9778a-89c5-48a9-8c4f-81177a19864a

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (u v : HElem) : det2 u v = -det2 v u := by
  unfold det2
  rw [Int.mul_comm u.x v.y, Int.mul_comm u.y v.x]
  omega
