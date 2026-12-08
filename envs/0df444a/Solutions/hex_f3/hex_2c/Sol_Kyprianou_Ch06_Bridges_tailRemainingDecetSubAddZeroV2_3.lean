-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingDecetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:01:17.188115+00:00
-- url     : https://prove2.me/submissions/ecfd1694-b1e4-487f-84e0-85da4b4ad5f9

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold l.untopD; first | rfl | ring | abel | norm_num | simp_all | grind)
