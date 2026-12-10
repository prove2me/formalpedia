-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.cert_torus_4x2_gauss_plaquette_and_loops
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:56:25.903976+00:00
-- url     : https://prove2.me/submissions/f0178660-eaa7-42d4-8b93-e8d2d0c1f64a

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2
theorem solution :
    (∀ vx : Fin 4, ∀ vy : Fin 2, ∀ px : Fin 4, ∀ py : Fin 2,
      parityBits 16 (torusStarMask 4 2 vx.val vy.val &&& torusPlaqMask 4 2 px.val py.val) = 0) ∧
    (∀ px : Fin 4, ∀ py : Fin 2,
      parityBits 16 (torus4x2PhiX &&& torusPlaqMask 4 2 px.val py.val) = 0 ∧
      parityBits 16 (torus4x2PhiY &&& torusPlaqMask 4 2 px.val py.val) = 0) ∧
    ((List.finRange 4).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusStarMask 4 2 x.val y.val) acc) 0 = 0) ∧
    ((List.finRange 4).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusPlaqMask 4 2 x.val y.val) acc) 0 = 0) ∧
    (∀ i : Fin 4, ∀ j : Fin 4, i.val < j.val →
      (torus4x2ColMask i.val &&& torus4x2ColMask j.val) = 0) ∧
    ((torus4x2ColMask 0 ||| torus4x2ColMask 1 ||| torus4x2ColMask 2 ||| torus4x2ColMask 3) = 65535) := by
  decide
