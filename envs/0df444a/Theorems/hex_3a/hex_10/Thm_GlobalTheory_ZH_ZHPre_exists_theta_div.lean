-- Prove2me | Theorems.hex_3a.hex_10.Thm_GlobalTheory_ZH_ZHPre_exists_theta_div
-- name    : GlobalTheory.ZH.ZHPre.exists_theta_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:44:36.100916+00:00
-- url     : https://prove2.me/theorems/3a102da5-da45-5777-98cb-52c89b468426
-- title:
--   ZHPre: exists theta div
-- statement:
--   The ZHPre construction uses the exists theta div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaDividedByConstantNonvanishingFibres.lean#L144-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaDividedByConstantNonvanishingFibres.lean#L144-L212

import Mathlib
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPointStatement
import Definitions.hex_25.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsAndLocalRegularity
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSupIIffAndHHEqKer
import Definitions.hex_7a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLocalHomOfTest
import Definitions.hex_89.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalThetaSectionFibreNonzeroStatement
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecGenericEqMulThetaStatement
import Definitions.hex_e7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericFibreSectionOfModelSectionStatement
import Definitions.hex_16.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorNormalisedMulByNIsoStatement
import Definitions.hex_f5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFrameIsUnitAlongSectionStatement
import Definitions.hex_a9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaMulRegularAndUnitAlongTorsionStatement
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClassicalPointFactorLargeModelStatement
import Definitions.hex_87.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelEqPullbackGroupSchemeStatement
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoPullbackUniformisedThetaModelStatement
import Definitions.hex_17.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointSpecialFibreSectionNeZeroStatement
import Definitions.hex_bc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPadicLiftTorsionPointInvertibleOrderStatement
import Definitions.hex_75.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralTorsionPointDescendsToModelStatement
import Definitions.hex_b6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionSectionEqIntegralPointAtTestStatement
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSectionRestrictionUnitTwistStatement
import Definitions.hex_a3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RestrictEqOfSameThetaMultipleStatement
import Definitions.hex_b2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlueSectionsSameThetaMultipleStatement
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
import Definitions.hex_56.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaDividedByConstantNonvanishingFibres
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ZHPre
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω]
variable {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} (Q : ZHPre ρ M U₀)

theorem GlobalTheory.ZH.ZHPre.exists_theta_div : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → GlobalTheory.Published.SemistableReductionSt → ThmUSt → Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (Q : ZHPre ρ M U₀), S.Big → S.Over₀ M U₀ → Q.Sec → Q.LocTheta → ∀ (W : M.Z.Opens) (x₀ : S.Gam), (∀ z ∈ W, x₀ ∈ S.supI M z) → ∃ σ ∈ secOn (LB.LinComb Q.L.L (K := Fin 1) (fun _ => 𝟙 Q.G.left) (fun _ => 1)) (Q.G.hom ⁻¹ᵁ W), GenVal ρ M U₀ Q.u₀ Q.G Q.φ Q.L.L Q.w 1 (fun _ : Unit => ρ.th₁) (fun _ => (S.th x₀)⁻¹) _ σ ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ M.Z), Set.range x ⊆ W → ∃ (g : Sp K ⟶ Q.G.left) (j : _), g ≫ Q.G.hom = x ∧ valF g _ (σ j) ≠ 0 := by sorry
