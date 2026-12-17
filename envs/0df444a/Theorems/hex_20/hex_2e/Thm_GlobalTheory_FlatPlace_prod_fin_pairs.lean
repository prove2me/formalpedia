-- Prove2me | Theorems.hex_20.hex_2e.Thm_GlobalTheory_FlatPlace_prod_fin_pairs
-- name    : GlobalTheory.FlatPlace.prod_fin_pairs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:02:04.593486+00:00
-- url     : https://prove2.me/theorems/202eabd4-1e16-53f2-b172-5277cde66e47
-- title:
--   Flat Place: prod fin pairs
-- statement:
--   The Flat Place construction uses the prod fin pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSignFlatDictionaryAtOnePlaceLargeDepth.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSignFlatDictionaryAtOnePlaceLargeDepth.lean#L35-L46

import Mathlib
import Definitions.hex_a8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsVEqOne
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_78.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompletionPlaceDataStatement
import Definitions.hex_50.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdEqSumOfFactorwiseLinearExpansionStatement
import Definitions.hex_e0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorPureTensorEqProdLocalFactorsStatement
import Definitions.hex_f4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameLatticePointsEqIntegralMatricesLargeDepthStatement
import Definitions.hex_72.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalCharacterComponentsLargeDepthStatement
import Definitions.hex_cc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DictionaryPointsLocalMatricesLargeDepthStatement
import Definitions.hex_88.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFrameOfGridLatticeLargeDepthStatement
import Definitions.hex_14.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiFrameOfGridLatticeLargeDepthStatement
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryScalarLargeDepthStatement
import Definitions.hex_e5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArrowLocalModelMovedFramesStatement
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeVacuumCombinationLocalModelStatement
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryDoubleStepAtPlaceStatement
import Definitions.hex_ff.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryLastTwoStepsAtPlaceStatement
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignFlatDictionaryAtOnePlaceLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlatPlace GlobalTheory.LocMod GlobalTheory.SplitWeil
open GlobalTheory.SplitFlip (Grid Edge oppositePath)
open GlobalTheory GlobalTheory.FlatPlace

theorem GlobalTheory.FlatPlace.prod_fin_pairs {m : ℕ} (hm : Even m) (g : Fin m → ℂ) :
    ∏ j, g j = ∏ l : Fin (m / 2), g ⟨2 * l, by have := l.2; omega⟩ * g ⟨2 * l + 1, by have := l.2; omega⟩ := by sorry
