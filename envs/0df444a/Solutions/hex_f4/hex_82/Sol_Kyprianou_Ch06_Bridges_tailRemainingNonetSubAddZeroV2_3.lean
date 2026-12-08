-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingNonetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:00:59.740903+00:00
-- url     : https://prove2.me/submissions/ab49a904-f87c-4123-b013-6130cf30cf41

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a := by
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
