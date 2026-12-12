-- Prove2me | solution 1 for MMSAuditStability.evalB_eq_of_bEq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:32:09.813961+00:00
-- url     : https://prove2.me/submissions/1c646f30-482b-4b91-8cf5-0ec623eb857c

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_a4.hex_d4.Thm_MMSAuditStability_evalB_norm

open MMSAuditStability

theorem solution (P Q : BPoly) (h : bEq P Q = true) (u w : Int) :
    evalB u w P = evalB u w Q := by
  have heq : bNorm P = bNorm Q := of_decide_eq_true h
  rw [← evalB_norm u w P, heq, evalB_norm u w Q]
