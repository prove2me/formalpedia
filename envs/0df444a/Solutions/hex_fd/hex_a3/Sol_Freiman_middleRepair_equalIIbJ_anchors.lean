-- Prove2me | solution 1 for Freiman.middleRepair_equalIIbJ_anchors
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:19:39.084473+00:00
-- url     : https://prove2.me/submissions/42e45bd7-3ecc-467a-9670-351c8a868188

import Theorems.hex_61.hex_33.Thm_Freiman_middleRepair_cert_interpret_J_anchors
import Theorems.hex_04.hex_66.Thm_Freiman_middleRepair_cert_actual_family
import Theorems.hex_1f.hex_3c.Thm_Freiman_middleRepair_goodness_criterion
import Theorems.hex_b3.hex_90.Thm_Freiman_middleRepair_child_regular
import Theorems.hex_07.hex_03.Thm_Freiman_middle_endpoint_order
import Definitions.hex_4f.hex_07.Def_Freiman_middleRepairLedger

open Freiman

theorem solution :
    ∀ c : MiddleCore, middleRegular c → middleRepairGood c → middleRowCondition c .equalIIbJ → middleRepairJAnchors c (middleRepairRowChildren c .equalIIbJ) := by
  intro c hr hg hc
  have hd : middleRepairCertDomain c 8 := ⟨hr,hg,hc⟩
  have ha := middleRepair_cert_actual_family c ⟨8,by decide⟩ hd
  exact middleRepair_cert_interpret_J_anchors middleRepair_goodness_criterion middleRepair_child_regular middle_endpoint_order c ⟨8,by decide⟩ hd ha (by rfl)
