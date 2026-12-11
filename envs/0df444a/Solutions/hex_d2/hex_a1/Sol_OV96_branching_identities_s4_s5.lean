-- Prove2me | solution 1 for OV96.branching_identities_s4_s5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:18:34.428681+00:00
-- url     : https://prove2.me/submissions/fb96209a-0e04-4b9c-ab80-04d6c037cb5c

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution :
    -- S_3 classes (1^3), (2,1), (3): F_1(B) = [3, -1, 0], det(B) = [1, -1, 1], chi_{(2,1)} = [2, 0, -1]
    (List.zipWith (· - ·) [3, -1, 0] [1, -1, 1] = [2, 0, -1]) ∧
    -- S_4 classes (1^4), (2,1^2), (2^2), (3,1), (4):
    -- F_2(B) - det(B) = [6,-2,2,0,0] - [1,-1,1,1,-1] = [5,-1,1,-1,1] = chi_{(2,2)} + chi_{(2,1,1)}
    (List.zipWith (· - ·) [6, -2, 2, 0, 0] [1, -1, 1, 1, -1] =
      List.zipWith (· + ·) [2, 0, 2, -1, 0] [3, -1, -1, 0, 1]) ∧
    -- F_2^per(B) = [6,0,-2,0,0] = chi_{(3,1)} + chi_{(2,1,1)}
    ([6, 0, -2, 0, 0] = List.zipWith (· + ·) [3, 1, -1, 0, -1] [3, -1, -1, 0, 1]) :=
  ⟨rfl, rfl, rfl⟩
