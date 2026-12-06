-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:28:50.933813+00:00
-- url     : https://prove2.me/submissions/3ad65ea8-a0ed-4731-8b18-d59b1c0a6983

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
import Theorems.hex_69.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_core
import Theorems.hex_e2.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_exists_ext
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_integral_of_places
import Theorems.hex_12.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_mem_range_of_val
import Theorems.hex_f2.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_torsVal_map
import Theorems.hex_75.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_valuation_le_one_of_isIntegral
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_97.hex_ea.Thm_GlobalTheory_ModelFacts_exists_rigPull
import Theorems.hex_9a.hex_45.Thm_GlobalTheory_exists_cdvr_completion_integral_iff
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_49.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_valOver
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis IsDedekindDomain Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem local_step {L : Type} [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) {K : Type} [Field K]
    (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K) (hT : TorsVal D.t.PP th y N T)
    (T₀ : CDVR) (io : K →+* T₀.Fr) (hio : ∀ a, io (c a) ∈ Set.range (algebraMap T₀.V T₀.Fr)) :
    io T ∈ Set.range (algebraMap T₀.V T₀.Fr) := by
  have hinj : Function.Injective (algebraMap T₀.V T₀.Fr) := IsFractionRing.injective _ _
  choose κf hκf using hio
  let κ : 𝓞 L →+* T₀.V :=
    { toFun := κf
      map_one' := hinj (by rw [hκf, map_one, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hκf, map_mul, map_mul, map_mul, hκf, hκf])
      map_zero' := hinj (by rw [hκf, map_zero, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hκf, map_add, map_add, map_add, hκf, hκf]) }
  have hκ : ∀ a, algebraMap T₀.V T₀.Fr (κ a) = io (c a) := hκf
  obtain ⟨T', φ, t', hφ, hloc, ⟨m⟩, ⟨P⟩⟩ := exists_ext D T₀ κ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T'.V
  let F := AlgebraicClosure T'.Fr
  obtain ⟨v, hv⟩ := exists_valOver hϖ F
  choose Q hQ using QForm.exists_QVal hϖ P.D
  have hj : Function.Injective ((algebraMap T'.V T'.Fr).comp φ) := (IsFractionRing.injective _ _).comp hφ
  let g : T₀.Fr →+* T'.Fr := IsFractionRing.lift hj
  have hg : ∀ a, g (algebraMap T₀.V T₀.Fr a) = algebraMap T'.V T'.Fr (φ a) := fun a => IsFractionRing.lift_algebraMap hj a
  let f : K →+* F := (algebraMap T'.Fr F).comp (g.comp io)
  let y₁ : Over.mk (spMap f ≫ spMap c) ⟶ D.t.G := Over.homMk (spMap f ≫ y.left) (by
    have := Over.w y
    simp only [Over.mk_left, Over.mk_hom, Category.assoc] at this ⊢
    rw [this])
  have hT₁ := torsVal_map D.t.PP th f y y₁ rfl N T hT
  obtain ⟨ω, hω⟩ := GlobalTheory.ModelFacts.exists_rigPull m
  obtain ⟨ω', hω'⟩ : ∃ ω' : LB.Iso P.U.LG.L (D.t.PP.L.pull m.φ),
      RigPull t'.G D.t.G (spMap (φ.comp κ)) m.φ ω' P.U.LG.rig D.t.PP.rig := by
    rw [P.bundle]
    exact ⟨ω, hω⟩
  have hb : spMap f ≫ spMap c = jFK (R := T'.V) F ≫ jK T'.V ≫ spMap (φ.comp κ) := by
    have e₁ : spMap f ≫ spMap c = spMap (f.comp c) := GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
    have e₂ : jK T'.V ≫ spMap (φ.comp κ) = spMap ((algebraMap T'.V T'.Fr).comp (φ.comp κ)) :=
      GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
    have e₃ : jFK (R := T'.V) F ≫ spMap ((algebraMap T'.V T'.Fr).comp (φ.comp κ)) =
        spMap ((algebraMap T'.Fr F).comp ((algebraMap T'.V T'.Fr).comp (φ.comp κ))) :=
      GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
    rw [e₂, e₃, e₁]
    congr 1
    ext a
    show algebraMap T'.Fr F (g (io (c a))) = algebraMap T'.Fr F (algebraMap T'.V T'.Fr (φ (κ a)))
    rw [← hκ, hg]
  have h0 := core D.t.PP th T'.V inferInstance ϖ hϖ P.D Q hQ F v hv P.A t'.G t'.semi P.U (spMap (φ.comp κ)) m.φ ω' hω'
    hb y₁ N (f T) hT₁
  exact RingHom.mem_range.1 (mem_range_of_val φ g hg hϖ hv (io T) h0)
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end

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
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP th y N T → IsIntegral ℤ T := by
  intro E _ _ _ H L _ _ D th K _ _ c y N T hT
  refine integral_of_places T fun w => ?_
  obtain ⟨T₀, iK, -, hiK⟩ := GlobalTheory.exists_cdvr_completion_integral_iff K w
  refine (hiK T).1 (local_step D th c y N T hT T₀ iK fun a => (hiK _).2 (valuation_le_one_of_isIntegral w ?_))
  exact (Algebra.IsIntegral.isIntegral (R := ℤ) a).map c.toIntAlgHom
