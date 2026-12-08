-- Prove2me | Theorems.hex_2a.hex_2d.Thm_GlobalTheory_RowLevel_Std_decomp
-- name    : GlobalTheory.RowLevel.Std.decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:47:27.632037+00:00
-- url     : https://prove2.me/theorems/2a2d299c-230d-55f9-b9f5-2441944b2b4b
-- title:
--   Std: decomp
-- statement:
--   The Std construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftLaws.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftLaws.lean#L128-L131

import Mathlib
import Definitions.hex_ce.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetLaw
import Definitions.hex_34.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLocalSourceLevelCharacter
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FoldrExtract
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdLocalParts
import Definitions.hex_c9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftLaws
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ab.hex_56.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_decomp
import Theorems.hex_15.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_decomp
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_71.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x8_decomp
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_FinPl_FrameLat_decomp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel
open GlobalTheory GlobalTheory.RowLevel GlobalTheory.RowLevel.Std
open GlobalTheory.LocMod GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel

theorem GlobalTheory.RowLevel.Std.decomp {D : D7} {c : Comm D} {v : VCom c} {n : ℕ} (G : Fin n → GLoc v) (hG : GPin G) (j : ℕ)
    (k : GA D (c.V j)) (hk : k ∈ grpAt (c.V j) (· ∈ v.gP)) :
    ∃ h : Fin n → GA D (c.V j), (∀ i b hb, ∃ x, (G i).Mat j b hb k x ∧ (ofSplit (G i).q).IsLoc ((G i).FY j b hb) (h i) x) ∧
      k = ((List.finRange n).map h).prod := by sorry
