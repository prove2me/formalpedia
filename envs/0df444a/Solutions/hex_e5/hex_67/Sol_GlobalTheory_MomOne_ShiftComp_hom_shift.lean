-- Prove2me | solution 1 for GlobalTheory.MomOne.ShiftComp.hom_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:00.165981+00:00
-- url     : https://prove2.me/submissions/72a0e0a5-a58b-410c-a70a-3609868aa0ca

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_5b.hex_0d.Thm_GlobalTheory_MomOne_Shift_shift_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ShiftComp
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ShiftComp
theorem _root_.solution {ζ : ℂ_[q]} (hζ : ‖ζ - 1‖ < 1) : Hom (shiftS ζ) where
  bd := (GlobalTheory.MomOne.Shift.shift_laws q ζ hζ).1
  add f g hf hg := ((GlobalTheory.MomOne.Shift.shift_laws q ζ hζ).2.1 f g hf hg).1
  mul f g hf hg := ((GlobalTheory.MomOne.Shift.shift_laws q ζ hζ).2.1 f g hf hg).2
  const := (GlobalTheory.MomOne.Shift.shift_laws q ζ hζ).2.2.1
end GlobalTheory.MomOne.ShiftComp
