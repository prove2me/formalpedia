-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.domTerm_E_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:04:23.926205+00:00
-- url     : https://prove2.me/submissions/a1f721d3-8560-4b8d-98c6-a4baf13f06c3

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
theorem _root_.solution {l e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (hre : r ^ e = ‖(l : K)‖) :
    DomTerm r (E K l e) 0 (r ^ e) := by
  refine ⟨pow_pos hr e, ?_, fun n => ?_, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  · rw [coeff_E (K := K) l e 0 he, if_neg he.ne, if_pos rfl, pow_zero, mul_one, hre]
  · rw [coeff_E (K := K) l e n he]
    split_ifs with h1 h2
    · rw [h1, norm_one, one_mul]
    · exact le_of_eq (by rw [h2, pow_zero, mul_one, hre])
    · rw [norm_zero, zero_mul]
      exact (pow_pos hr e).le
end GlobalTheory.BK.Cycle
