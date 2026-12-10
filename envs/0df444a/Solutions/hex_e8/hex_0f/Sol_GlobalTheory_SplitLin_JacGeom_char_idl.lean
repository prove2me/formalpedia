-- Prove2me | solution 1 for GlobalTheory.SplitLin.JacGeom.char_idl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:48:56.962878+00:00
-- url     : https://prove2.me/submissions/4ac58adf-7733-462c-9a8d-accb7f53f0c4

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMomentMatrixTransform
import Definitions.hex_aa.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterNormOneUnit
import Definitions.hex_19.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomSuppSplit
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_09.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjective
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_a3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksSubOne
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharEqAddEquivAddHaarChar
import Definitions.hex_55.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicEqSpanPure
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_f6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentMapsForThetaTriple
import Definitions.hex_2a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumTwistedVacuumConditionDoubledLattic
import Definitions.hex_73.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleSplittingPairIdentityStatement
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelDoubleSplittingStatement
import Definitions.hex_4f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleScalingLocalIdentityStatement
import Definitions.hex_75.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleScalingLocalEquivarianceStatement
import Definitions.hex_76.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelCompactEquivarianceStatement
import Definitions.hex_d4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleScalingIwasawaDecompositionStatement
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelUnitaryConjugateStatement
import Definitions.hex_43.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelCompactConjugateExistsStatement
import Definitions.hex_e1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelUnitaryIntertwinesStatement
import Definitions.hex_e8.hex_57.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SplitLin
import Theorems.hex_75.hex_15.Thm_GlobalTheory_SplitLin_OppLagr_chrW_comp
import Theorems.hex_a0.hex_ce.Thm_GlobalTheory_SplitLin_JacGeom_chr_idl
import Theorems.hex_41.hex_69.Thm_GlobalTheory_SplitLin_JacGeom_absE_idl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c5.hex_57.Thm_GlobalTheory_Div_CoordOpp_incM_map_piW
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_Div_CoordOpp_piW_cA
import Theorems.hex_3c.hex_9d.Thm_GlobalTheory_Div_CoordOpp_unit_map
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_FourSumComposition_piW_cA
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ec.hex_0c.Thm_GlobalTheory_OppLinChar_piW_cA
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_RootEx_OpELevi_nabs_mul
import Theorems.hex_3e.hex_3d.Thm_GlobalTheory_RootEx_OpELevi_nabs_pos
import Theorems.hex_11.hex_96.Thm_GlobalTheory_SplitFlip_apow_inv
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_SplitWeil_Model_nabs_mul
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_19.hex_f1.Thm_GlobalTheory_SplitWeil_nabs_mul
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b8.hex_47.Thm_GlobalTheory_SrcHalfOne_piW_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.KSplit
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped Matrix
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.SplitLin GlobalTheory.SplitLin.JacGeom
open Matrix GlobalTheory.SplitGLLift GlobalTheory.KSplit
open GlobalTheory.Div.CoordOpp (piW_cA incM_map_piW unit_map)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
namespace GlobalTheory.SplitLin.JacGeom
theorem _root_.solution (h : IsCMExt F E σ) (χ : Chr F E) {m : ℕ}
    (hχ : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ m) (t : E →ₐ[F] Fv F v) (x y : (Fv F v)ˣ) (a : ℕ) :
    (χ (idl h t (x, y⁻¹)) : ℂ) * (((absE F E (idl h t (x, y⁻¹)) : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ) =
      (chrW χ t x : ℂ) * GlobalTheory.SplitFlip.apow x ((a : ℂ) / 2) * ((chrW χ t y : ℂ) * GlobalTheory.SplitFlip.apow y (-(a : ℂ) / 2)) := by
  rw [chr_idl, absE_idl, GlobalTheory.SplitLin.OppLagr.chrW_comp h χ hχ, MonoidHom.inv_apply, map_inv, inv_inv, ← GlobalTheory.SplitWeil.nabs_mul,
    Complex.ofReal_cpow (GlobalTheory.SplitWeil.nabs_pos _ _).le, neg_div, ← GlobalTheory.SplitFlip.apow_inv]
  have := GlobalTheory.SplitFlip.apow_mul x y⁻¹ ((a : ℂ) / 2)
  rw [GlobalTheory.SplitFlip.apow] at this
  push_cast
  rw [this]
  ring
end GlobalTheory.SplitLin.JacGeom
