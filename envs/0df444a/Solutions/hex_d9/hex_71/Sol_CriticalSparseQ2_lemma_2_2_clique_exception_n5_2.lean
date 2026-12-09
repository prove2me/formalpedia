-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_2_clique_exception_n5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:06:57.112197+00:00
-- url     : https://prove2.me/submissions/161175e5-894d-46b1-94e7-9ebb02900ee0

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution : 3 * (3 - 1) ≤ 2 * (5 - 2) ∧ 5 < 2 * 3 :=
  ⟨by decide, by decide⟩
