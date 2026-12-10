-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Sl.IntTors.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:24.505974+00:00
-- url     : https://prove2.me/submissions/d8123780-747e-442c-906b-34c42e5ae66f

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Definitions.hex_96.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasis
import Definitions.hex_ed.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLocalExtension
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsClosed
import Definitions.hex_d4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCompleteDVRCompletionIntegralIff
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_d2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelTraitExtensionPolarisedFlatBundleIso
import Definitions.hex_96.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniformisedChartAfterValuationRingExt
import Definitions.hex_5d.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValExt
import Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
import Theorems.hex_db.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_polAt_generic
import Theorems.hex_28.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_injective_of_charZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ClosedPol_spMap_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_DatUniq_polAt_pull
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_Ex_UnifModel_exists_split
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_7d.hex_d0.Thm_GlobalTheory_LN_uDvrSt_holds
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_85.hex_73.Thm_ReciprocityTheory_PGsh_Up_PullbackHopfOrder_exists_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis IsDedekindDomain Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
theorem _root_.solution {L : Type} [Field L] [NumberField L] (D : PPData H L) (T₀ : CDVR) (κ : 𝓞 L →+* T₀.V) :
    ∃ (T' : CDVR) (φ : T₀.V →+* T'.V) (t' : SAB H (Sp T'.V)), Function.Injective φ ∧ IsLocalHom φ ∧
      Nonempty (SABMap t' D.t (spMap (φ.comp κ))) ∧ Nonempty (PELUnif (maximalIdeal T'.V) t') := by
  obtain ⟨t, ⟨m₁⟩⟩ : ∃ t : SAB H (Sp T₀.V), Nonempty (SABMap t D.t (spMap κ)) := by
    obtain ⟨PP₁, cub₁, sym₁, adj₁, prim₁, m₁, -⟩ := sabPull Out.CubePf.cubePull (spMap κ) D.t
    exact ⟨_, ⟨m₁⟩⟩
  have : CharZero T₀.Fr := charZero_of_injective_algebraMap (IsFractionRing.injective T₀.V T₀.Fr)
  let ψ : 𝓞 L →+* T₀.Fr := (algebraMap T₀.V T₀.Fr).comp κ
  have hψ : Function.Injective ψ := injective_of_charZero ψ
  let ιL : L →+* T₀.Fr := IsFractionRing.lift hψ
  have hιL : ∀ a : 𝓞 L, ιL (algebraMap (𝓞 L) L a) = ψ a := fun a => IsFractionRing.lift_algebraMap hψ a
  have hp : PolAt t (jK T₀.V) := GlobalTheory.DatUniq.polAt_pull m₁ (polAt_generic D) (jK T₀.V) (spMap ιL)
    ((GlobalTheory.Ex.UnifModel.spMap_comp hιL).trans (GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl).symm)
  let F := AlgebraicClosure (FractionRing T₀.V)
  have hF : Function.Injective (algebraMap T₀.V F) := by
    rw [IsScalarTower.algebraMap_eq T₀.V (FractionRing T₀.V) F]
    exact (algebraMap (FractionRing T₀.V) F).injective.comp (IsFractionRing.injective T₀.V _)
  have : FaithfulSMul T₀.V F := (faithfulSMul_iff_algebraMap_injective _ _).2 hF
  have : Algebra.IsAlgebraic T₀.V F := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing T₀.V)).2 inferInstance
  obtain ⟨W, hd, hc, hf, hs⟩ := GlobalTheory.Ex.UnifModel.exists_split T₀.V F t.G t.semi
  have hi : Function.Injective (algebraMap T₀.V W) := fun _ _ h => hF (congrArg (fun z : W => (z : F)) h)
  have hz : CharZero W := charZero_of_injective_ringHom hi
  have : FaithfulSMul T₀.V W := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have hl : IsLocalHom (algebraMap T₀.V W) := inferInstance
  obtain ⟨PP', cub, sym, adj, prim, m, -⟩ := sabPull Out.CubePf.cubePull (spMap (algebraMap T₀.V W)) t
  have j : Function.Injective ((algebraMap W (FractionRing W)).comp (algebraMap T₀.V W)) :=
    (IsFractionRing.injective W _).comp hi
  let g : FractionRing T₀.V →+* FractionRing W := IsFractionRing.lift j
  have hp' := GlobalTheory.DatUniq.polAt_pull m hp (jK W) (spMap g)
    ((GlobalTheory.Ex.UnifModel.spMap_comp (IsFractionRing.lift_algebraMap j)).trans
      (GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl).symm)
  obtain ⟨P, -⟩ := GlobalTheory.LN.uDvrSt_holds E H W ⟨hd, hc, hz⟩ _ hp' hs
  obtain ⟨n, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m₁ m
  have e : spMap (algebraMap T₀.V W) ≫ spMap κ = spMap ((algebraMap T₀.V W).comp κ) :=
    GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
  exact ⟨{ V := W }, algebraMap T₀.V W, _, hi, hl, ⟨e ▸ n⟩, ⟨P⟩⟩
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
