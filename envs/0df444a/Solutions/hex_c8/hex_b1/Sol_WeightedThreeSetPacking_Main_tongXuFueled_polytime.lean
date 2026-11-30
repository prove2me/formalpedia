-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.tongXuFueled_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:06:31.214388+00:00
-- url     : https://prove2.me/submissions/2c8305df-0cb8-41f0-b62a-e471d8766423

import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_4a.hex_d1.Thm_WeightedThreeSetPacking_Main_encodeInput_injective
import Theorems.hex_8c.hex_3f.Thm_WeightedThreeSetPacking_Main_encodeOutput_injective
import Theorems.hex_77.hex_a2.Thm_WeightedThreeSetPacking_Main_tongXuFueled_multitape_polytime

open WeightedThreeSetPacking.Main

theorem solution :
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput tongXuAlgorithmFueled) :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (encIn := ⟨encodeInput, encodeInput_injective⟩) (encOut := ⟨encodeOutput, encodeOutput_injective⟩)
    (tongXuFueled_multitape_polytime encodeInput_injective encodeOutput_injective)
