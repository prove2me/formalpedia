-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.domTerm_E_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:03:57.704844+00:00
-- url     : https://prove2.me/submissions/36065d97-c176-4f45-b3d5-b74be8aca512

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_52.hex_a8.Thm_GlobalTheory_BK_Cycle_coeff_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution {l e : ℕ} (he : 0 < e) (hl : ‖(l : K)‖ < 1) : DomTerm 1 (E K l e) e 1 := by
  refine ⟨one_pos, ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [coeff_E (K := K) l e e he, if_pos rfl, norm_one, one_pow, mul_one]
  · rw [coeff_E (K := K) l e n he, one_pow, mul_one]
    split_ifs
    · rw [norm_one]
    · exact hl.le
    · rw [norm_zero]
      exact zero_le_one
  · rw [coeff_E (K := K) l e n he, one_pow, mul_one, if_neg hn.ne]
    split_ifs
    · exact hl
    · rw [norm_zero]
      exact zero_lt_one
end GlobalTheory.BK.Cycle
