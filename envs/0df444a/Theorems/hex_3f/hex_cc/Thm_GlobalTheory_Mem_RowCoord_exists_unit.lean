-- Prove2me | Theorems.hex_3f.hex_cc.Thm_GlobalTheory_Mem_RowCoord_exists_unit
-- name    : GlobalTheory.Mem.RowCoord.exists_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:58:13.74546+00:00
-- url     : https://prove2.me/theorems/3fcc9228-7b12-5a71-bc98-94940f1ff90b
-- title:
--   Row Coord: exists unit
-- statement:
--   The Row Coord construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegralOfLine.lean#L83-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegralOfLine.lean#L83-L159

import Mathlib
import Definitions.hex_cd.hex_77.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JoinEquivEqAtReference
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamRdefEqSgTrue
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_34.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfLine
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_2f.hex_51.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_unit
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_32.hex_22.Thm_GlobalTheory_FrameGram_exists_unit
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_GenLimit_exists_unit
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_16.hex_69.Thm_GlobalTheory_MemLoc_LogEx_exists_unit
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_95.hex_37.Thm_GlobalTheory_TransferCompare_BoundedDenominators_exists_unit
import Theorems.hex_76.hex_b6.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_exists_unit
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_e2.hex_04.Thm_Reformulated_AutPerF_IsPrimitive_exists_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowCoord
open NumberField Module Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.Mem.RowCoord.exists_unit (S : GSD K) (hG : S.Good 1) (hR : S.Rat) (hp : ∀ x, S.pair x x = 0 → x = 0) (σ : K →+* ℂ)
    {V' W ι' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V'] [AddCommGroup W] [Module ℂ W]
    [Fintype ι'] (b' : Basis ι' K V') (c0 : V' →ₛₗ[σ] W) (hli : LinearIndependent ℂ fun i => c0 (b' i))
    (p' : V' →ₗ⋆[K] V' →ₗ[K] K) (e e0 : S.V ≃ₗ[K] V') (c : S.Cl) (d : S.D) (μ : ℂ)
    (H : ∀ φ : S.EqFun, c0 (e (φ.1 (S.outSec.rep c))) = μ • c0 (e0 (φ.1 d))) (φ : S.EqFun) (hφ : φ.1 (S.outSec.rep c) ≠ 0)
    (er : ∀ i j, b'.repr (e (S.bV i)) j ∈ cmMax K) (er0 : ∀ i j, b'.repr (e0 (S.bV i)) j ∈ cmMax K)
    (pe : ∀ x y, p' (e x) (e y) = S.pair x y) (pe0 : ∀ x y, p' (e0 x) (e0 y) = S.pair x y)
    (le : (S.Nab (S.outSec.rep c)).map ((e : S.V →ₗ[K] V').restrictScalars (𝓞 K)) =
      (S.Nab d).map ((e0 : S.V →ₗ[K] V').restrictScalars (𝓞 K))) :
    ∃ u : (𝓞 K)ˣ, σ ((u : 𝓞 K) : K) = μ ∧ ((u : 𝓞 K) : K) ∈ cmMax K ∧ star ((u : 𝓞 K) : K) * ((u : 𝓞 K) : K) = 1 := by sorry
