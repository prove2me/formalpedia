-- Prove2me | solution 1 for Freiman.middleRepair_equalIShort_goodness
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:19:07.919998+00:00
-- url     : https://prove2.me/submissions/984363c5-8719-4d02-bb40-a7768f5fa609

import Theorems.hex_e0.hex_c1.Thm_Freiman_middleRepair_cert_interpret_goodness
import Theorems.hex_04.hex_66.Thm_Freiman_middleRepair_cert_actual_family
import Theorems.hex_1f.hex_3c.Thm_Freiman_middleRepair_goodness_criterion
import Theorems.hex_b3.hex_90.Thm_Freiman_middleRepair_child_regular
import Theorems.hex_07.hex_03.Thm_Freiman_middle_endpoint_order
import Definitions.hex_4f.hex_07.Def_Freiman_middleRepairLedger

open Freiman

theorem solution :
    ∀ c : MiddleCore, middleRegular c → middleRepairGood c → middleRowCondition c .equalIShort → ∀ d ∈ middleRepairRowChildren c .equalIShort, middleRepairGood d := by
  intro c hr hg hc
  have hd : middleRepairCertDomain c 3 := ⟨hr,hg,hc⟩
  have ha := middleRepair_cert_actual_family c ⟨3,by decide⟩ hd
  exact middleRepair_cert_interpret_goodness middleRepair_goodness_criterion middleRepair_child_regular middle_endpoint_order c ⟨3,by decide⟩ hd ha
