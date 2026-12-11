-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm16_optical_bloch_rabi_threshold_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:40:48.416329+00:00
-- url     : https://prove2.me/submissions/aca8cf91-5b6d-44cd-b0a3-869ae3e8be7d

import Theorems.hex_95.hex_af.Thm_BohrBochnerOpticalBloch_sq_nonneg

open BohrBochnerOpticalBloch

theorem solution (gd gu Om : Int)
    (hgd : 0 < gd) (hgu : 0 < gu) (hle : gu <= gd) :
    let c1 := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)
    let c2 := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (gd * gd + 2 * gd * gu + 3 * gu * gu)
    c2 - c1 = 4 * Om * Om * (gd - gu) * (gd + gu) /\ 0 <= c2 - c1 := by
  constructor
  · grind
  · have hOm : 0 <= Om * Om := sq_nonneg Om
    have hdiff : 0 <= gd - gu := by omega
    have hsum : 0 <= gd + gu := by omega
    have h1 : 0 <= 4 * (Om * Om) := by omega
    have h2 : 0 <= (gd - gu) * (gd + gu) := Int.mul_nonneg hdiff hsum
    have h3 : 0 <= (4 * (Om * Om)) * ((gd - gu) * (gd + gu)) := Int.mul_nonneg h1 h2
    have heq : (gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (gd * gd + 2 * gd * gu + 3 * gu * gu)) -
               (gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)) =
               (4 * (Om * Om)) * ((gd - gu) * (gd + gu)) := by grind
    rw [heq]
    exact h3
