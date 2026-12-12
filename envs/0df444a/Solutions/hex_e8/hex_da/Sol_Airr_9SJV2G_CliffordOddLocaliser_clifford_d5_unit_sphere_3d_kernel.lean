-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_unit_sphere_3d_kernel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:43:23.518627+00:00
-- url     : https://prove2.me/submissions/e12b2883-b268-4986-a8bd-7b5de3cfd66b

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    (∀ r : Fin 16, mv16I d5Sphere1Int kv0 r = 0) ∧
    (∀ r : Fin 16, mv16I d5Sphere1Int kv1 r = 0) ∧
    (∀ r : Fin 16, mv16I d5Sphere1Int kv2 r = 0) ∧
    ip16I kv0 kv0 = 1 ∧ ip16I kv1 kv1 = 2 ∧ ip16I kv2 kv2 = 1 ∧
    ip16I kv0 kv1 = 0 ∧ ip16I kv0 kv2 = 0 ∧ ip16I kv1 kv2 = 0 := by
  decide
