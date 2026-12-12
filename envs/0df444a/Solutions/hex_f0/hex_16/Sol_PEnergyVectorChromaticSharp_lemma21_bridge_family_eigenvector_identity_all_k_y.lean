-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.lemma21_bridge_family_eigenvector_identity_all_k_y
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:23:59.921392+00:00
-- url     : https://prove2.me/submissions/5c509123-c5d9-46e1-99f4-ca8071db8a03

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution
    (k y z eps alpha : Int)
    (hz : (k - 1) * z = 1 - y)
    (hrow0 : eps - (1 - eps) * y = alpha * y)
    (hrowk : (1 - eps) * z + eps * y = alpha) :
    ((1 - eps) * (-y) + eps = alpha * y) ∧
    (eps * (-y) + (1 - eps) * (-z) = -alpha) ∧
    ((1 - eps) + (k - 2 + eps) * (-z) = (k - 1) * alpha * z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_neg]; omega
  · rw [Int.mul_neg, Int.mul_neg]; omega
  · have h1 : (k - 1) * alpha * z = alpha * ((k - 1) * z) := by ac_rfl
    rw [h1, hz, Int.mul_sub, Int.mul_one]
    have h2 : (k - 2 + eps) * (-z) = -((k - 1) * z) + (1 - eps) * z := by
      have : (k - 2 + eps) = (k - 1) - (1 - eps) := by omega
      rw [this, Int.mul_neg, Int.sub_mul]; omega
    rw [h2, hz]
    have h3 : (1 - eps) * y = y - eps * y := by rw [Int.sub_mul, Int.one_mul]
    omega
