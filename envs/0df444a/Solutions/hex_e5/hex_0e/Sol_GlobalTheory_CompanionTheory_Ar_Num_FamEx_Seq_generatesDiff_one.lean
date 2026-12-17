-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.Seq.generatesDiff_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:05:55.39943+00:00
-- url     : https://prove2.me/submissions/c6b1720b-b5a2-4048-a25b-560ac9fc546b

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_5a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHoldsStatement
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_44.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeRelayStatement
import Definitions.hex_a3.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeDegreeStatement
import Definitions.hex_1f.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmEmbeddingConjugateCompatStatement
import Definitions.hex_ca.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeHeightStatement
import Definitions.hex_00.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeValueStatement
import Definitions.hex_ce.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeRelayStatement
import Definitions.hex_54.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeCountStatement
import Definitions.hex_cd.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualRankBoundStatement
import Definitions.hex_cc.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeDegree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Seq
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.Seq
theorem _root_.solution {O Ω E : Type} [CommRing O] [Field Ω] [Algebra O Ω] [Field E] [NumberField E]
    (R : Subalgebra O Ω) (σ : E →+* Ω) (h1 : ∀ a : 𝓞 E, ∃ o : O, algebraMap O Ω o = σ (a : E))
    (h2 : ∃ x ∈ differentIdeal ℤ (𝓞 E), ∃ o : O, algebraMap O Ω o * σ (x : E) = 1) :
    HT.GeneratesDiff σ (1 : R) := by
  have hmem : ∀ a : 𝓞 E, σ (a : E) ∈ R := fun a => by
    obtain ⟨o, ho⟩ := h1 a
    rw [← ho]
    exact R.algebraMap_mem o
  obtain ⟨x, hx, o, ho⟩ := h2
  unfold HT.GeneratesDiff
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, map_one]
    have : (1 : Ω) = (algebraMap O R o) • σ (x : E) := by
      rw [← ho]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, -, rfl⟩
    have : σ (z : E) = (⟨σ (z : E), hmem z⟩ : R) • algebraMap R Ω 1 := by
      rw [map_one]; exact (_root_.mul_one _).symm
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.Seq
