-- Prove2me | solution 1 for TractableDRO.Unified.theorem_2_upper
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:27.095897+00:00
-- url     : https://prove2.me/submissions/829c9edc-f1ef-40ff-b0f1-cc9402383a55

import Mathlib
import Definitions.hex_30.hex_e8.Def_TractableDRO_Unified_Model
import Theorems.hex_58.hex_ab.Thm_TractableDRO_MeanCov_theorem_2_upper

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Matrix

theorem solution {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (Sig : Matrix (Fin N) (Fin N) ℝ) (Vhat : Set (Fin n → ℝ)) (r0 : ℝ) (r : Fin n → ℝ) :
    TractableDRO.MeanSupport.worstCase (TractableDRO.MeanCov.family2 F Sig Vhat) r0 r ≤
      TractableDRO.MeanCov.pi2 F Sig Vhat r0 r := by
  exact TractableDRO.MeanCov.theorem_2_upper F Sig Vhat r0 r

#print axioms solution
