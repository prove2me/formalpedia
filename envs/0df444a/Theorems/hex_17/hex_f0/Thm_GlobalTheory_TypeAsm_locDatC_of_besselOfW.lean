-- Prove2me | Theorems.hex_17.hex_f0.Thm_GlobalTheory_TypeAsm_locDatC_of_besselOfW
-- name    : GlobalTheory.TypeAsm.locDatC_of_besselOfW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:43:30.463806+00:00
-- url     : https://prove2.me/theorems/17f0a1cb-b7e5-5ff0-a756-ce7a586aa60c
-- title:
--   Type Asm: loc Dat C of bessel Of W
-- statement:
--   The Type Asm construction uses the loc Dat C of bessel Of W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocDatCOfBesselOfW.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocDatCOfBesselOfW.lean#L15-L26

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b9.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GoodLoc
import Definitions.hex_13.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopLocPf
import Definitions.hex_80.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ChoiceFinal
import Definitions.hex_af.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefWeightedLocUncond
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstFactDecLow
import Definitions.hex_ba.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocDatCOfBesselOfW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.TypeAsm

theorem GlobalTheory.TypeAsm.locDatC_of_besselOfW (hBW : Formalism.L2.SG.LocWSOf.BesselOfW) : LocDatC := by sorry
