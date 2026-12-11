-- Prove2me | solution 1 for ChvatalOneHard398.SAT.proposition_16_unique_candidates
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:01:52.362157+00:00
-- url     : https://prove2.me/submissions/9ed0dd48-20de-4d14-89da-2b5197a694a7

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding
import Theorems.hex_49.hex_be.Thm_ChvatalOneHard398_SAT_proposition_16

open ChvatalOneHard398.SAT in
theorem solution (a : ChvatalOneHard398.SAT.Params) (ha : a.Valid)
    (hthin : ChvatalOneHard398.SAT.IsThin a) :
    Subsingleton (ChvatalOneHard398.SAT.candidateVectors a) := by
  obtain ⟨_, h⟩ := ChvatalOneHard398.SAT.proposition_16
  obtain ⟨_, _, ⟨e⟩, hthin', _⟩ := h a ha
  haveI : Subsingleton (ChvatalOneHard398.SAT.assignments (ChvatalOneHard398.SAT.latticeFormula a)) := (hthin' hthin).2
  exact Equiv.subsingleton e.symm
