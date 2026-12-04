-- Prove2me | Theorems.hex_45.hex_a5.Thm_GlobalTheory_AbelianLetters_exists_subspace_isometric
-- name    : GlobalTheory.AbelianLetters.exists_subspace_isometric
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:34.050196+00:00
-- url     : https://prove2.me/theorems/45a5f0b4-46fd-5c48-9edf-28e29ee15d66
-- title:
--   Abelian Letters: exists subspace isometric
-- statement:
--   The Abelian Letters construction uses the exists subspace isometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSubspaceIsometric.lean#L104-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSubspaceIsometric.lean#L104-L205

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcModelWitnessExtensionStatement
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsBigOPowIffIteratedFDerivEqZero
import Definitions.hex_65.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertTrivialOfNowhereVanishing
import Definitions.hex_9d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCharacterRatioExpMulStatement
import Definitions.hex_9e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioDifferentiableAtOriginStatement
import Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEqStatement
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangentStatement
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioEqTorusCoordOverOriginStatement
import Definitions.hex_1c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLinearLiftAdditiveHolomorphicAbelianStatement
import Definitions.hex_52.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEntireUnitAppellHumbertFrameRatioStatement
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FactorCommutatorEqOfNonvanishingStatement
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaCharOffNeZeroDifferentiableQuasiPeriodicStatement
import Definitions.hex_4e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRealSpanPeriodsOfCharacterKernelStatement
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open GlobalTheory GlobalTheory.AbelianLetters
open AppellHumbertTrivial

theorem GlobalTheory.AbelianLetters.exists_subspace_isometric : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) (n' : ℕ) (sB : ∀ Tt : Over (Sp ℂ), (Tt ⟶ a.D₀.P.A) → Out.GtPt a.D₀ Tt), 0 < n' → (∀ Tt b, (sB Tt b).b = b ^ n') → (∀ Tt b b', Out.GtPt.IsAdd (sB Tt b) (sB Tt b') (sB Tt (b * b'))) → (∀ (Tt Tt' : Over (Sp ℂ)) (h : Tt' ⟶ Tt) b, Out.GtPt.IsPull h.left (sB Tt b) (sB Tt' (h ≫ b))) → ∃ V : Submodule ℂ (Fin g → ℂ), (∀ z ∈ V, z ∈ Submodule.span ℝ {p | ∃ v, Ha.y v = 0 ∧ p = Ha.P₀ v}) ∧ ∀ (v : epsR ℂ ⟶ a.D₀.P.A) (ν : Out.GtPt a.D₀ (epsR ℂ)) (z : Fin g → ℂ), IsTangent v → Out.GtPt.IsPull (spMap (epsScaleR ((n' : ℂ)⁻¹))) (sB (epsR ℂ) v) ν → AnVec Ha ν z → z ∈ V ∧ ∀ (w : ℂ) (Hm : Matrix (Fin g) (Fin g) ℂ) (x : ℝ), Ha.T < w.im → IsRiem Fu Ha.i (Ha.Pw w) Hm → Arch.IsLieNormAt a.D₀.P v (RingHom.id ℂ) x → x = Real.log (Real.pi * (hermForm Hm z z).re) / 2 := by sorry
