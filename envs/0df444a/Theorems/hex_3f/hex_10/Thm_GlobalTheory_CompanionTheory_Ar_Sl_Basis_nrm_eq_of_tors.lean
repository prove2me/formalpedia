-- Prove2me | Theorems.hex_3f.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_nrm_eq_of_tors
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Basis.nrm_eq_of_tors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:08:22.478291+00:00
-- url     : https://prove2.me/theorems/3f100dc5-8d42-5630-9c20-7f8b3f9d2140
-- title:
--   Basis: nrm eq of tors
-- statement:
--   The Basis construction uses the nrm eq of tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaSectionsBounded.lean#L290-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaSectionsBounded.lean#L290-L323

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_b6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtension
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_34.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberFieldStatement
import Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominatorStatement
import Definitions.hex_64.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionFieldExtensionExistsStatement
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBoundStatement
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_59.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaSectionsBounded
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Basis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
  {L' : Type} [Field L'] [NumberField L'] [Algebra L L']

theorem GlobalTheory.CompanionTheory.Ar.Sl.Basis.nrm_eq_of_tors (D : PPData H L) (D' : PPData H L') (e : D.Ext D') (th : Out.H0 D.t.PP.L 1) {m : ℕ} (hm : 1 ≤ m)
    (hg : D'.g = D.g) (x : Over.mk (baseF L (RingHom.id L')) ⟶ D.t.G) (hx : x ^ m = 1)
    (s s' : Out.H0 D'.t.PP.L (m ^ 2)) (d : 𝓞 L') (hd : d ≠ 0)
    (hs : ∀ j, s.f j = constFn D'.t.G.hom _ d * s'.f j) (hrel : Rel D D' e th m x s d)
    (σ' : L' →+* ℂ) (a' : D'.Frame σ') (a0 : ArchFrame D.t.PP (emb (σ'.comp (algebraMap L L'))) D'.g)
    (hpt : ∀ w, a0.pt w = a'.pt w ≫ e.φ) (hHm : a0.Hm = a'.Hm) (θ : (Fin D'.g → ℂ) → ℂ) (hθ : a0.IsFn th θ)
    (f : (Fin D'.g → ℂ) → ℂ) (hf : a'.IsFn s' f) (r : Fin D'.g → ℂ) (hr : a0.pt r = spMap σ' ≫ x.left)
    (w : Fin D'.g → ℂ) (N : ℕ) (hN : 1 ≤ N) (hw : (N : ℂ) • w ∈ a'.u.Λ) :
    a'.nrm (m ^ 2) f w = a'.nrm 1 θ (r + (m : ℂ) • w) := by sorry
