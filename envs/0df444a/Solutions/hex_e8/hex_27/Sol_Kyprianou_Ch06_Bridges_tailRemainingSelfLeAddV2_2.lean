-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingSelfLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:15:34.592889+00:00
-- url     : https://prove2.me/submissions/da6fc069-7257-4bf4-8912-7a49eb70dd38

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t : NNReal) :
    l.untopD 0 - s ≤ l.untopD 0 - s + t := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold l.untopD; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
