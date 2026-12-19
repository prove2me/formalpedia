-- Prove2me | Theorems.hex_12.hex_f5.Thm_GlobalTheory_ThHeckeU_eval_sum_kmap
-- name    : GlobalTheory.ThHeckeU.eval_sum_kmap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:38:28.47309+00:00
-- url     : https://prove2.me/theorems/12f52121-5bb7-557d-bdf4-f99e3c5b7661
-- title:
--   Th Hecke U: eval sum kmap
-- statement:
--   The Th Hecke U construction uses the eval sum kmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOperatorUpperULCommuteScaleOne.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOperatorUpperULCommuteScaleOne.lean#L35-L46

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumAtCuspHahnCoeffOfIntegralExponentsStatement
import Definitions.hex_5f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondCommutesHeckeUStatement
import Definitions.hex_68.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeNormGamma1PrimePowInvariantStatement
import Definitions.hex_b6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeNormPreservesDeltaPowerConditionStatement
import Definitions.hex_1a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNormStatement
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Definitions.hex_ee.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBSuccCoeffCong
import Definitions.hex_64.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowCalculusStatement
import Definitions.hex_2c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOperatorUpperULCommuteScaleOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThHeckeU

theorem GlobalTheory.ThHeckeU.eval_sum_kmap {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ)
    (s : Finset ℕ) (σ : ℕ → (X.K ≃+* X.K)) (x : X.Khat l) (f : X.Kˣ)
    (h : AdicCompletion.eval (idl l) (X.Kl l) n x = X.cls l n f) :
    AdicCompletion.eval (idl l) (X.Kl l) n (∑ j ∈ s, X.kmap l (σ j) x) =
      X.cls l n (∏ j ∈ s, Units.map (σ j).toMonoidHom f) := by sorry
