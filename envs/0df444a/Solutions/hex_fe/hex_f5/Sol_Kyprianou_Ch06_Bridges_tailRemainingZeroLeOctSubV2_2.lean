-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeOctSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:13:52.674027+00:00
-- url     : https://prove2.me/submissions/7fc85e95-24ce-4e17-9f7d-0b4e70e5a8ec

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold l.untopD; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
