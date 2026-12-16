-- Prove2me | solution 1 for GlobalTheory.ThK.BotRam.inv_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:57:31.035713+00:00
-- url     : https://prove2.me/submissions/590ac8ac-df1c-47aa-9fc9-81b97489cabb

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
import Theorems.hex_14.hex_3d.Thm_GlobalTheory_ThK_BotRam_val_mul_le
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {n d : ℕ}
namespace GlobalTheory.ThK.BotRam
theorem _root_.solution {t : K} {h H : Matrix (Fin n) (Fin n) K} (hH : H * h = 1)
    (hh : ∀ i j, w ((h - 1) i j) ≤ w t) (hi : ∀ i j, w (H i j) ≤ 1) : ∀ i j, w ((H - 1) i j) ≤ w t := by
  intro i j
  have e : H - 1 = -(H * (h - 1)) := by
    rw [Matrix.mul_sub, hH, Matrix.mul_one, neg_sub]
  rw [e, Matrix.neg_apply, w.map_neg]
  exact (val_mul_le w hi hh i j).trans_eq (one_mul _)
end GlobalTheory.ThK.BotRam
