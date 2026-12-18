-- Prove2me | Theorems.hex_21.hex_d6.Thm_GlobalTheory_AdForm_ram_iff_scalar_ram
-- name    : GlobalTheory.AdForm.ram_iff_scalar_ram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:26:30.258776+00:00
-- url     : https://prove2.me/theorems/21d67c87-87f0-55cd-b607-e7d359cc3179
-- title:
--   Ad Form: ram iff scalar ram
-- statement:
--   The Ad Form construction uses the ram iff scalar ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistRamifiedIffScalarFormsRamified.lean#L38-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistRamifiedIffScalarFormsRamified.lean#L38-L72

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_41.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistLevelStabiliserAtLevelPrimeProofStatement
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedLevelStabilizerIffAllDataStatement
import Definitions.hex_47.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarFormsOnChartsOfTrueColumnTupleStatement
import Definitions.hex_f3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelsRepsRepresentUnitaryDoubleCosetsStatement
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_93.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleColumnScalarAdelicFormContinuousStatement
import Definitions.hex_44.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiamondTranslatesScalarFormsSumIffStatement
import Definitions.hex_7a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistRamifiedIffScalarFormsRamified
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdForm

theorem GlobalTheory.AdForm.ram_iff_scalar_ram : TwRam' := by sorry
