-- Prove2me | solution 1 for PositivityTheory.Xgn.exists_function_on_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:40.627004+00:00
-- url     : https://prove2.me/submissions/58347f61-3d71-4de8-b413-701a931a3855

import Mathlib
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_15.hex_f4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionOnChart
import Theorems.hex_bc.hex_6f.Thm_PositivityTheory_Xgn_FunctionOnChart_zloc_range
import Theorems.hex_ff.hex_20.Thm_PositivityTheory_Xgn_FunctionOnChart_zloc_le
import Theorems.hex_2e.hex_77.Thm_PositivityTheory_Xgn_FunctionOnChart_main
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_a4.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_ChartFType_main
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_db.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Num_ConstClosure_charZero_of_isArithVar
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_T_arith_variety_coord_ideal
import Theorems.hex_3f.hex_21.Thm_GlobalTheory_T_hodge_tate_free_integral_models
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 1) → ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω] (m : Ideal A) [m.IsPrime], (p : A) ∈ m → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω] (c' : ∀ k, J k), mseg y c' ≠ 0 → IsNoetherianRing (CR O y c') ∧ IsIntegrallyClosed (CR O y c') ∧ IsFractionRing (CR O y c') Ω := by
  intro E _ _ _ H D l Xo c O₀ _ β Y S Ω _ K _ _ J _ y 𝔐 d hV p _ hpS A _ _ _ m _ hp O _ _ _ _ _ _ _ c' hc'
  haveI : CharZero Ω := GlobalTheory.CompanionTheory.Ar.Num.ConstClosure.charZero_of_isArithVar hV
  obtain ⟨-, -, -, hA, -⟩ := GlobalTheory.T.arith_variety_coord_ideal E H D l Xo c O₀ β Y S Ω K J y 𝔐 d hV A
  obtain ⟨-, -, -, -, -, -, hch⟩ := GlobalTheory.T.hodge_tate_free_integral_models E H D l Xo c O₀ β Y S Ω K J y 𝔐 p hpS
    (PositivityTheory.Xgn.FunctionOnChart.zloc Ω p) (PositivityTheory.Xgn.FunctionOnChart.zloc_range Ω p)
  obtain ⟨-, h1, h2, -⟩ := hch c' hc'
  refine ⟨?_, PositivityTheory.Xgn.FunctionOnChart.main m O (Set.range fun j => mseg y j / mseg y c')
    (PositivityTheory.Xgn.FunctionOnChart.zloc_le m O p hp) (fun a => ?_) h1 h2⟩
  · haveI : Algebra.FiniteType O (Algebra.adjoin O (Set.range fun j => mseg y j / mseg y c')) :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
    exact Algebra.FiniteType.isNoetherianRing O (Algebra.adjoin O (Set.range fun j => mseg y j / mseg y c'))
  · have h : algebraMap A Ω a ∈ Algebra.adjoin ℤ (Set.range fun j => mseg y j / mseg y c') := hA c' hc' a
    generalize algebraMap A Ω a = x at h
    induction h using Algebra.adjoin_induction with
    | mem t ht => exact Algebra.subset_adjoin ht
    | algebraMap n => simpa using intCast_mem _ n
    | add s t _ _ hs ht => exact add_mem hs ht
    | mul s t _ _ hs ht => exact mul_mem hs ht
end PositivityTheory.Xgn
