-- Prove2me | solution 1 for GlobalTheory.SubringSeries.psubst_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:36:16.358017+00:00
-- url     : https://prove2.me/submissions/675198b6-e3ec-41ce-b28b-59ee1fa389f7

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_2d.hex_05.Thm_P2M_GlobalTheory_SubringSeries_finsum_mem__7f0383285be5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution {a b : MvPowerSeries κ K} (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b)
    (f : PowerSeries K) (c : K)
    (h : ∀ d : ℕ, C (c * PowerSeries.coeff d f) * (a ^ d - b ^ d) ∈ intS A κ) :
    C c * (f.subst a - f.subst b) ∈ intS A κ := by
  intro n
  rw [coeff_C_mul, map_sub, PowerSeries.coeff_subst ha, PowerSeries.coeff_subst hb,
    ← finsum_sub_distrib (PowerSeries.coeff_subst_finite ha f n) (PowerSeries.coeff_subst_finite hb f n), mul_finsum]
  refine finsum_mem' fun d => ?_
  have := h d n
  rw [coeff_C_mul, map_sub] at this
  simpa [mul_sub, mul_assoc] using this
end GlobalTheory.SubringSeries
