-- Prove2me | Theorems.hex_18.hex_af.Thm_GlobalTheory_MomOne_Shift_coeff_shiftS
-- name    : GlobalTheory.MomOne.Shift.coeff_shiftS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:38:55.308891+00:00
-- url     : https://prove2.me/theorems/18af429a-a97e-4c93-825e-e136e7063bac
-- title:
--   Shift: coeff shift S
-- statement:
--   The Shift construction uses the coeff shift S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffShiftS.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffShiftS.lean#L33-L35

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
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

theorem GlobalTheory.MomOne.Shift.coeff_shiftS (ζ : ℂ_[q]) (f : ℂ_[q]⟦X⟧) (n : ℕ) :
    coeff n (shiftS ζ f) = ∑' m, coeff m f * coeff n (sS ζ ^ m) := by sorry
