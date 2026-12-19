-- Prove2me | Theorems.hex_26.hex_51.Thm_GlobalTheory_HilbertThetaSeries_DualLevel_relIndex_map_LL
-- name    : GlobalTheory.HilbertThetaSeries.DualLevel.relIndex_map_LL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:21:36.496888+00:00
-- url     : https://prove2.me/theorems/2651c77a-02f6-5bdc-b781-5b07539d7ca2
-- title:
--   Dual Level: rel Index map LL
-- statement:
--   The Dual Level construction uses the rel Index map LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/DualLatticeIndexEqDiscrPowMulDetPow.lean#L177-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/DualLatticeIndexEqDiscrPowMulDetPow.lean#L177-L204

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Definitions.hex_ef.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DualLevel

theorem GlobalTheory.HilbertThetaSeries.DualLevel.relIndex_map_LL : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix κ κ ℤ), G.det ≠ 0 → ((LL F κ).map (Matrix.vecMulLinear (G.map (Int.cast : ℤ → F))).toAddMonoidHom).relIndex (LL F κ) = G.det.natAbs ^ Module.finrank ℚ F := by sorry
