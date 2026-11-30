-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.constantCoeff_shiftS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:26.62745+00:00
-- url     : https://prove2.me/submissions/713a9185-9ade-4241-90b3-ca12e3dd51f0

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_MomOne_Shift_coeff_sS_pow
import Theorems.hex_18.hex_af.Thm_GlobalTheory_MomOne_Shift_coeff_shiftS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Shift
theorem _root_.solution (ζ : ℂ_[q]) (f : ℂ_[q]⟦X⟧) :
    constantCoeff (shiftS ζ f) = ev f (ζ - 1) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftS]
  simp [coeff_sS_pow, ev]
end GlobalTheory.MomOne.Shift
