-- Prove2me | Theorems.hex_32.hex_dc.Thm_GlobalTheory_ThK_BotRam_exists_box_subset
-- name    : GlobalTheory.ThK.BotRam.exists_box_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:43:42.776065+00:00
-- url     : https://prove2.me/theorems/32dc0b8f-b605-5e42-9def-353fe293f7f8
-- title:
--   Bot Ram: exists box subset
-- statement:
--   The Bot Ram construction uses the exists box subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralNonvanishing.lean#L164-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralNonvanishing.lean#L164-L194

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_92.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocal
import Definitions.hex_7e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryAction
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_e1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryAction
import Definitions.hex_75.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalUnramifiedVector
import Definitions.hex_81.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryLiftTendstoOne
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalSphericalValue
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizingWeightEqualOffPlaceMasses
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_0e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetLatStabMemNhds
import Definitions.hex_1f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocal
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterTrivialMatrixLatticeOpenCompactBasis
import Definitions.hex_ba.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralNonvanishing
import Theorems.hex_d1.hex_c8.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_Sys_box
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6d.hex_8d.Thm_GlobalTheory_LocMod_Inhab_exists_box_subset
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_dd.hex_da.Thm_GlobalTheory_SplitWeil_FourierPi_exists_box_subset
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.BotRam
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.ThK.BotRam.exists_box_subset (hO : CompactSpace (v.adicCompletionIntegers F)) {m p : ℕ}
    {V : Set (Matrix (Fin m) (Fin p) (v.adicCompletion F))} (hV : V ∈ 𝓝 0) :
    ∃ t : v.adicCompletion F, t ≠ 0 ∧ Valued.v t < 1 ∧ box m p t ⊆ V := by sorry
