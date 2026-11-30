-- Prove2me | Theorems.hex_14.hex_f2.Thm_GlobalTheory_HCXi_VLev_parabolic_mulVec_e0_smul
-- name    : GlobalTheory.HCXi.VLev.parabolic_mulVec_e0_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T07:33:36.841348+00:00
-- url     : https://prove2.me/theorems/14f21355-a634-4136-830e-38d1432875f1
-- title:
--   VLev: parabolic mul Vec e0 smul
-- statement:
--   The VLev construction uses the parabolic mul Vec e0 smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/HalfVolumeLeviRecursion.lean#L159-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/HalfVolumeLeviRecursion.lean#L159-L170

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ParabolicLineStabilizerLeviStatement
import Definitions.hex_42.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveStatement
import Definitions.hex_27.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HalfVolumeLeviRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.VLev

theorem GlobalTheory.HCXi.VLev.parabolic_mulVec_e0_smul {k r' : ℕ} {p : Mat k (1 + r')} (hp : p ∈ Pset k (1 + r')) :
    ∃ a : ℂ, p *ᵥ e0 k r' = a • e0 k r' := by sorry
