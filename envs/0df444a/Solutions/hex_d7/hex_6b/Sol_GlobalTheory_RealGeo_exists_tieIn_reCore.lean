-- Prove2me | solution 1 for GlobalTheory.RealGeo.exists_tieIn_reCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:27.149379+00:00
-- url     : https://prove2.me/submissions/b006a6c7-78b0-44e9-8420-57c013095032

import Mathlib
import Definitions.hex_08.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothModelsOnThetaTargetsStatement
import Definitions.hex_50.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateReferenceCharactersGoodEmbeddingsStatement
import Definitions.hex_c2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrthonormalBaseFramesFlagDomainModelsStatement
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDictionaryCoreLawsBaseFrameChangeStatement
import Definitions.hex_93.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoreLawsForReplacedHeckeCharactersStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoreCompatibleAdelicDataCharacters
import Theorems.hex_d7.hex_7b.Thm_Formalism_IndefR_FWT_tieIn_top
import Theorems.hex_54.hex_52.Thm_GlobalTheory_T_exists_conjugate_reference_characters_good_embeddings
import Theorems.hex_df.hex_4c.Thm_GlobalTheory_T_exists_core_laws_for_replaced_hecke_characters
import Theorems.hex_1d.hex_c0.Thm_GlobalTheory_T_exists_dictionary_core_laws_baseFrame_change
import Theorems.hex_e0.hex_22.Thm_GlobalTheory_T_exists_orthonormal_baseFrames_flag_domain_models
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_T_lowest_kType_smooth_models_on_theta_targets
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RealGeo
namespace GlobalTheory.RealGeo
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F), VolTieG D → LawsJ T → LawsCore T.toCore → AlgTie T → R.toLevCh.Is A.μ0 → ValKs R → FrameKs T.Q.c.F R.MW → ∃ dict mu chiW x₀, TieIn (reCore T dict mu chiW x₀ T.cE) R (kapTop D) (v0 R) ∧ LawsCore (reCore T dict mu chiW x₀ T.cE).toCore := by
  intro D G _ _ Pl0 T0 A T _ R hvol hJ hC ha hlev hval hfr
  obtain ⟨chiW, hchi, hchi'⟩ := GlobalTheory.T.exists_conjugate_reference_characters_good_embeddings D G Pl0 T0 A T R hJ.pins ha hlev hval
  obtain ⟨x₀, hx, hx'⟩ := GlobalTheory.T.exists_orthonormal_baseFrames_flag_domain_models D G Pl0 T0 A T R hJ ha hfr
  obtain ⟨mu, hJ1, hC1⟩ := GlobalTheory.T.exists_core_laws_for_replaced_hecke_characters D T chiW hJ hC hchi'
  obtain ⟨dict, hJ2, hC2⟩ := GlobalTheory.T.exists_dictionary_core_laws_baseFrame_change D (reCore T T.dict mu chiW T.x₀ T.cE) x₀ hvol hJ1 hC1 hx'
  exact ⟨dict, mu, chiW, x₀, tieIn_top (reCore T dict mu chiW x₀ T.cE) R hJ2 ha
    (GlobalTheory.T.lowest_kType_smooth_models_on_theta_targets D G Pl0 T0 A T.Q.c.F R) hchi hx, hC2⟩
end GlobalTheory.RealGeo
