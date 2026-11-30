-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_q_bound_e46d3c607b46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:11:31.839981+00:00
-- url     : https://prove2.me/submissions/0dc986b6-d9ba-4f9e-9d9b-bec6d6f06c4e

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {m k r c cf a2 : ℝ} (hm : m = 2 * r + 2) (hr : 0 ≤ r) (hk : m + 3 ≤ k) (hc : 0 ≤ c) (hcf : cf ≤ m)
    (ha2 : a2 ≤ k) :
    (r + 1) * (4 * (c * k) + 4 * (c * (k + m) * m + c * cf) + 4 * (c * r ^ 2) + a2 / 2 + 12 * (r + 1) ^ 2) + 1 ≤
      (9 * c + 3) * k * m ^ 2 := by
  subst hm
  have hs0 : 0 ≤ r + 1 := by linarith
  have hs1 : 1 ≤ r + 1 := by linarith
  have hk2 : 2 * (r + 1) ≤ k := by linarith
  have hk5 : 5 ≤ k := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hck : 0 ≤ c * k := mul_nonneg hc hk0
  have P1 : c * cf * (r + 1) ≤ c * (2 * r + 2) * (r + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcf hc) hs0
  have P2 : a2 * (r + 1) ≤ k * (r + 1) := mul_le_mul_of_nonneg_right ha2 hs0
  have P3 : c * r ^ 2 * (r + 1) ≤ c * (r + 1) ^ 2 * (r + 1) := by
    have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc) hs0
  have hss : r + 1 ≤ (r + 1) ^ 2 := by nlinarith
  have Q1 : c * k * (r + 1) ≤ c * k * (r + 1) ^ 2 := mul_le_mul_of_nonneg_left hss hck
  have Q2 : c * (r + 1) ^ 2 * (2 * (r + 1)) ≤ c * (r + 1) ^ 2 * k :=
    mul_le_mul_of_nonneg_left hk2 (by positivity)
  have Q3 : c * (r + 1) ^ 2 * 5 ≤ c * (r + 1) ^ 2 * k :=
    mul_le_mul_of_nonneg_left hk5 (by positivity)
  have Q4 : k * (r + 1) ≤ k * (r + 1) ^ 2 := mul_le_mul_of_nonneg_left hss hk0
  have Q5 : (r + 1) ^ 2 * (2 * (r + 1)) ≤ (r + 1) ^ 2 * k :=
    mul_le_mul_of_nonneg_left hk2 (by positivity)
  have Q6 : (r + 1) ^ 2 * 5 ≤ (r + 1) ^ 2 * k := mul_le_mul_of_nonneg_left hk5 (by positivity)
  have Q7 : 1 ≤ (r + 1) ^ 2 := by nlinarith
  nlinarith [P1, P2, P3, Q1, Q2, Q3, Q4, Q5, Q6, Q7, mul_nonneg hc hs0]
end Formalism.MainNotions.BridgeLemma₂
