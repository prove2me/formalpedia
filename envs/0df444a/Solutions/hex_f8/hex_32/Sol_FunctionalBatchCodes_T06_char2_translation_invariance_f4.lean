-- Prove2me | solution 1 for FunctionalBatchCodes.T06_char2_translation_invariance_f4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:15:49.053698+00:00
-- url     : https://prove2.me/submissions/23bd0696-db7b-4a0a-aa1f-7c5f0c4f63d5

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ x y delta : Fin 4, f4Add (f4Add x delta) (f4Add y delta) = f4Add x y := by
  decide
