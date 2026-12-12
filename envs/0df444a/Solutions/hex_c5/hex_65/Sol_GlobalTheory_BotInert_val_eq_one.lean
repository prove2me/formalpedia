-- Prove2me | solution 1 for GlobalTheory.BotInert.val_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:15:07.699955+00:00
-- url     : https://prove2.me/submissions/c16a08f0-539a-416d-9f5d-88c171ca47fb

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
import Definitions.hex_ed.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalIn
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSelfDualLatticeSplitPlaceDictionary
import Definitions.hex_b7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalStabilizerMem
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompact
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_75.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsSphSec
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralOrbitDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_BaseIdeleTriv_mem_aboveF
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_af.hex_1a.Thm_GlobalTheory_LFun_UnrAt_locChar_eq_val
import Theorems.hex_88.hex_ac.Thm_GlobalTheory_LFun_ideleMap_localIdele
import Theorems.hex_a5.hex_02.Thm_GlobalTheory_LFun_isUnram_iff
import Theorems.hex_00.hex_72.Thm_GlobalTheory_LFun_isUnram_of_isInertAt
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_48.hex_42.Thm_GlobalTheory_LFun_under_eq_of_isInertAt
import Theorems.hex_9a.hex_f0.Thm_GlobalTheory_LFun_valuation_up
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_LFun_valued_alg
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_Mem_EtaExt_mem_aboveF
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_36.hex_99.Thm_GlobalTheory_WeilM_ResEtaPow_triv_of_even
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
noncomputable section
open GlobalTheory GlobalTheory.BotInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.BotInert
theorem _root_.solution {χ : Chr F E} {K : Subgroup (AF F)ˣ} {d : ℕ} (hχ : ResEtaPow K χ d) (hd : Even d) {v : Pl F}
    {w : HeightOneSpectrum (𝓞 E)} (hw : Formalism.UG.IsInertAt F E v w) (hu : UnrAt χ w) : val χ w = 1 := by
  have h := under_eq_of_isInertAt hw
  have e : aboveF (L := E) F v = {w} := by
    ext u
    rw [mem_aboveF, Finset.mem_singleton]
    exact InertChart.under_eq_iff hw u
  have h0 : ∀ a, χ (ideleMap F E a) = 1 := hχ.triv_of_even hd
  have h1 := congrArg χ (ideleMap_localIdele (E := E) v (Formalism.L2.Host.unif v)).symm
  rw [h0, e, Finset.prod_singleton] at h1
  have h2 := congrArg Circle.toUnits h1
  rw [map_one] at h2
  refine Eq.trans (hu.locChar_eq_val ?_).symm h2
  refine (valued_alg w (algebraMap F E (Formalism.L2.Host.unif v : Fˣ))).trans ?_
  rw [valuation_up h, isUnram_iff.1 (isUnram_of_isInertAt hw) w h, pow_one, ← valued_alg]
  exact Formalism.L2.Host.unif_spec v
end GlobalTheory.BotInert
