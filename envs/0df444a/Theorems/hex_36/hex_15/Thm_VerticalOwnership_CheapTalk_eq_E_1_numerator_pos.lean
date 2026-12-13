-- Prove2me | Theorems.hex_36.hex_15.Thm_VerticalOwnership_CheapTalk_eq_E_1_numerator_pos
-- name    : VerticalOwnership.CheapTalk.eq_E_1_numerator_pos
-- status  : Proved
-- author  : @もち
-- created : 2026-12-13T04:04:55.113347+00:00
-- url     : https://prove2.me/theorems/3615d597-aa8a-5fa0-bdda-5b024c75a8d5
-- title:
--   (E.1) numerator of the cheap-talk threshold is positive
-- statement:
--   Under the standing assumptions, the retailer's operational profit in the low demand state with no advance order is strictly larger at capacity $K_H$ than at $K_L$: $\pi_r(0,K_H\mid\mu_L)-\pi_r(0,K_L\mid\mu_L)>0$.
-- source:
--   Avinadav, Shamir, Partial Vertical Ownership, Capacity Investment and Information Exchange in a Supply Chain (Management Science), p. 45, Appendix E, (E.1): positivity of the numerator and denominator of the cheap-talk threshold

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting

open MeasureTheory ProbabilityTheory Filter Topology

namespace VerticalOwnership.CheapTalk

theorem eq_E_1_numerator_pos (M : Model) (hM : M.Standing) :
    0 < M.πr M.μL 0 M.KH - M.πr M.μL 0 M.KL := by sorry

end VerticalOwnership.CheapTalk
