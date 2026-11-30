-- Prove2me | solution 1 for Freiman.middleRepair_mixedB_step
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:20:11.488442+00:00
-- url     : https://prove2.me/submissions/9a8bc0fe-e0f3-477c-ab15-9b5683e626c8

import Theorems.hex_43.hex_1f.Thm_Freiman_middleRepair_mixedB_contacts
import Theorems.hex_22.hex_4c.Thm_Freiman_middleRepair_mixedB_goodness
import Theorems.hex_22.hex_0f.Thm_Freiman_middleRepair_row_regular_proper
import Theorems.hex_b3.hex_90.Thm_Freiman_middleRepair_child_regular
import Theorems.hex_97.hex_4d.Thm_Freiman_middleRepair_mixedB_outer
import Theorems.hex_1b.hex_08.Thm_Freiman_middle_interval_chain
import Definitions.hex_40.hex_4c.Def_Freiman_middleRepair

open Freiman

theorem solution :
    ∀ (c : MiddleCore) (t : ℝ), middleRegular c → middleRepairGood c → middleRowCondition c .mixedB → t∈middleCover c →
      middleRealized c t ∨ ∃ d : MiddleCore, middleRegular d ∧ middleRepairGood d ∧ middleRepairProper c d ∧ t∈middleCover d := by
  intro c t hc hg hr ht
  have hcontact := middleRepair_mixedB_contacts c hc hg hr
  have hgood := middleRepair_mixedB_goodness c hc hg hr
  have hreg := middleRepair_row_regular_proper middleRepair_child_regular c .mixedB hc
  have hout := middleRepair_mixedB_outer c hc hg hr
  have hmem := middle_interval_chain _ _ _ hcontact hout.1 hout.2 ht
  rcases hmem with ⟨d, hd, htd⟩
  exact Or.inr ⟨d, (hreg d hd).1, hgood d hd, (hreg d hd).2, htd⟩
