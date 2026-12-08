-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeTripleSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:13:50.49432+00:00
-- url     : https://prove2.me/submissions/3d67afc7-111a-4137-a8a2-38dcd290157a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u : NNReal) :
    0 ≤ l.untopD 0 - s - t - u := by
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
