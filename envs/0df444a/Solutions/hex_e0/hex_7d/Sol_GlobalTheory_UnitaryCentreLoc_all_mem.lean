-- Prove2me | solution 1 for GlobalTheory.UnitaryCentreLoc.all_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:09:41.887619+00:00
-- url     : https://prove2.me/submissions/1bd1a984-4d59-4736-aa83-6e7590617c3e

import Mathlib
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DatumLevelHyperspecialOffFinitePlaces
import Definitions.hex_63.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeFrameChainStatement
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_21.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterAdelicUnitaryGroupScalarAtFinitePlace
import Theorems.hex_bd.hex_77.Thm_P2M_GlobalTheory_UnitaryCentreLoc_cT_add__d3d59ddd3c05
import Theorems.hex_8d.hex_27.Thm_P2M_GlobalTheory_UnitaryCentreLoc_cT_sub__60d3037044d0
import Theorems.hex_84.hex_e4.Thm_P2M_GlobalTheory_UnitaryCentreLoc_cT_smul__61f87d53944f
import Theorems.hex_45.hex_e0.Thm_GlobalTheory_UnitaryCentreLoc_lie_mem
import Theorems.hex_b3.hex_6f.Thm_P2M_GlobalTheory_UnitaryCentreLoc_cT_cT__d82b7a02acd0
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_0d.hex_a4.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_inv_neg
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_68.hex_88.Thm_P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCentreLoc
open Matrix Formalism.UG
variable {E R' : Type} [Field E] [CharZero E] [CommRing R'] {n : Type} [Fintype n] [DecidableEq n]
  (σ : E →+* E) (J : Matrix n n E) (φ : E →+* R') (Z : Matrix n n R')
namespace GlobalTheory.UnitaryCentreLoc
theorem _root_.solution (hσσ : ∀ x, σ (σ x) = x) {δ : E} (hδ0 : δ ≠ 0) (hδ : σ δ = -δ) (hJh : cT σ J = J)
    (hJ : IsUnit J.det) (hZ : ∀ g ∈ UJ σ J, (g : Matrix n n E) ∈ commSub φ Z) (M : Matrix n n E) :
    M ∈ commSub φ Z := by
  have key : ∀ K : Matrix n n E, cT σ K = -K → K * J ∈ commSub φ Z := fun K hK =>
    lie_mem σ J φ Z hZ hJ (by rw [_root_.Formalism.UG.cT_mul, hJh, hK, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc])
  have h2 : σ ((2 : E)⁻¹) = (2 : E)⁻¹ := by rw [map_inv₀, map_ofNat]
  set N := M * J⁻¹ with hN
  set K₁ := (2 : E)⁻¹ • (N - cT σ N) with hK₁
  set K₂ := ((2 : E)⁻¹ * δ⁻¹) • (N + cT σ N) with hK₂
  have c₁ : cT σ K₁ = -K₁ := by
    rw [hK₁, cT_smul', h2, cT_sub', cT_cT' σ hσσ, ← smul_neg, neg_sub]
  have c₂ : cT σ K₂ = -K₂ := by
    rw [hK₂, cT_smul', cT_add', cT_cT' σ hσσ, map_mul, h2, map_inv₀, hδ, ← smul_neg, add_comm (cT σ N),
      inv_neg, mul_neg, neg_smul, smul_neg]
  have hsum : N = K₁ + δ • K₂ := by
    rw [hK₁, hK₂, smul_smul, mul_comm δ, mul_assoc, inv_mul_cancel₀ hδ0, mul_one, ← smul_add]
    rw [sub_add_add_cancel, ← two_smul E N, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hM : M = K₁ * J + δ • (K₂ * J) := by
    rw [← Matrix.smul_mul, ← Matrix.add_mul, ← hsum, hN, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ,
      Matrix.mul_one]
  rw [hM]
  exact Submodule.add_mem _ (key K₁ c₁) (Submodule.smul_mem _ _ (key K₂ c₂))
end GlobalTheory.UnitaryCentreLoc
