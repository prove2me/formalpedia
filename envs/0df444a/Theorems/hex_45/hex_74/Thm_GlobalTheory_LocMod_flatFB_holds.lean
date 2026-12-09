-- Prove2me | Theorems.hex_45.hex_74.Thm_GlobalTheory_LocMod_flatFB_holds
-- name    : GlobalTheory.LocMod.flatFB_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:38:14.766846+00:00
-- url     : https://prove2.me/theorems/457492d5-6054-5719-8f6a-2839c7e9e979
-- title:
--   Loc Mod: flat FB holds
-- statement:
--   The Loc Mod construction uses the flat FB holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapFourierJacobiToBesselLocalModel.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapFourierJacobiToBesselLocalModel.lean#L18-L36

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapLawsFactorFourierJacobiSourceStatement
import Definitions.hex_06.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontriviaStatement
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatSchwartzAddSmulStatement
import Definitions.hex_73.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatFourierJacobiToBesselColumnMulLawsStatement
import Definitions.hex_e2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiBesselFlatMapRowMultiplicationStatement
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFreeStatement
import Definitions.hex_c3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiBesselFlatMapUnipotentLawStatement
import Definitions.hex_81.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiBesselFlatMapFactorIsLocalModelStatement
import Definitions.hex_28.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapFourierJacobiToBesselLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.StepData
noncomputable section
open GlobalTheory GlobalTheory.LocMod

theorem GlobalTheory.LocMod.flatFB_holds : ∀ (D : D7), FlatLaw D → GlobalTheory.FinPl.FlatLaws D → OmLoc D → FlatFB D := by sorry
