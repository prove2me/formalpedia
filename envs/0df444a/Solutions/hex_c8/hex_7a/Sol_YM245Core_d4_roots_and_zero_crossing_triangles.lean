-- Prove2me | solution 1 for YM245Core.d4_roots_and_zero_crossing_triangles
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:58:27.293801+00:00
-- url     : https://prove2.me/submissions/90e2e3d5-cb72-4609-91ea-5986ffedc0fd

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem solution :
    d4Roots.length = 24 ∧
    d4PosRootsPure.length = 12 ∧
    allL isD4Root d4Roots = true ∧
    allL (fun r => Nat.beq (countTrisFor r) 8) d4Roots = true ∧
    totalOrderedTris = 192 ∧
    allIncidentTrisSpanLe1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
