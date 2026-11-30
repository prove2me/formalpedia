-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.norm_constantCoeff_shift_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:31:35.312972+00:00
-- url     : https://prove2.me/submissions/a7224bb4-3094-46b8-bd91-4d823e80c680

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
import Theorems.hex_21.hex_d7.Thm_GlobalTheory_MomOne_Basic_shiftS_X
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_MomOne_Shift_bd_shiftS
import Theorems.hex_54.hex_b9.Thm_GlobalTheory_MomOne_Shift_shiftS_X
import Theorems.hex_f0.hex_6f.Thm_GlobalTheory_MomOne_Shift_shiftS_mul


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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f)
    (h0 : constantCoeff f = 0) : ‖constantCoeff (shiftS ζ f)‖ < 1 := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr h0
  have hg : Bd 1 g := fun n => by simpa [coeff_succ_X_mul] using hf (n + 1)
  have hX : Bdd (X : ℂ_[q]⟦X⟧) := ⟨1, fun n => by rw [coeff_X]; split_ifs <;> simp⟩
  have hs := Shift.bd_shiftS h hg 0
  rw [Shift.shiftS_mul h hX ⟨1, hg⟩, Shift.shiftS_X, map_mul, norm_mul]
  rw [coeff_zero_eq_constantCoeff_apply] at hs
  have : constantCoeff (C ζ * (1 + X) - 1 : ℂ_[q]⟦X⟧) = ζ - 1 := by simp
  rw [this]
  exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt h
end GlobalTheory.MomOne.SmallTranslate
