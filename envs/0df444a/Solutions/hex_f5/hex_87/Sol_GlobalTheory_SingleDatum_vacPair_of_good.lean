-- Prove2me | solution 1 for GlobalTheory.SingleDatum.vacPair_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:02.790308+00:00
-- url     : https://prove2.me/submissions/aee513e6-1b57-486c-b34c-c8a1138dd509

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasInfExpMulOfIsOpenKer
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_20.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ConstantUniqueOfEqProduct
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_9b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramAtOfUnramOutside
import Theorems.hex_8c.hex_b6.Thm_GlobalTheory_SingleDatum_BasePair_unramAt_of_unramOutside
import Theorems.hex_b6.hex_e2.Thm_GlobalTheory_SingleDatum_BasePair_unramAt_mul
import Theorems.hex_e9.hex_0f.Thm_GlobalTheory_SingleDatum_BasePair_unramAt_inv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_34.hex_b1.Thm_GlobalTheory_AdTh_PairModel_unramAt_of_everywhere
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_ExportSeries_Base_admitted_mono
import Theorems.hex_77.hex_00.Thm_GlobalTheory_ExportSeries_PlacesOK_mono
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_ExportSeries_SplitSet_mono
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_ExportSeries_UnivTwist_Good_mono
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_PlaceDiv_exists_factor
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_27.hex_f3.Thm_GlobalTheory_RealFockAction_hasInfExp_mul_of_isOpen_ker
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_SingleDatum_IsInert_mono
import Theorems.hex_7d.hex_05.Thm_GlobalTheory_UnRep_Compare_RepStatement_mono
import Theorems.hex_c0.hex_32.Thm_GlobalTheory_VacuumCharacter_exists_factor
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory.SingleDatum.BasePair
namespace GlobalTheory.SingleDatum
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (B : Base V W), B.Good → StdBase B → ∀ ω : PairRep V W, B.IsWeil 1 ω → VacPair B.F.ψ B.F.θ V W (B.mu * 1) (B.mu * 1 * B.eta⁻¹) ω B.F.ΛS B.F.ΛT B.F.sT B.F.f₀ := by
  intro D V W B hB hS ω hω
  obtain ⟨hg, hsig, hV, hW, hstd⟩ := hS
  have hpq : ∀ τ, B.w.p τ + B.w.q τ = W.rank := fun τ => by
    have := (GlobalTheory.Mem.SignatureFactor.exists_factor _ _ _ _ (hB.sigOK (tauE D τ))).1
    rw [← hB.sig τ] at this
    exact this
  obtain ⟨s, hs⟩ := hB.odd
  have expMu : ∀ τ, ∃ a : ℤ, HasInfExp D (B.mu * 1) τ a := fun τ => by
    refine ⟨B.w.c τ - s + B.w.q τ, ?_⟩
    have e : (((B.w.c τ - s + B.w.q τ : ℤ)) : ℚ) = (B.w.c τ : ℚ) - ((B.w.p τ : ℚ) - B.w.q τ) / 2 + 1 / 2 := by
      have h1 : (B.w.p τ : ℚ) + B.w.q τ = 2 * s + 1 := by exact_mod_cast (hpq τ).trans hs
      push_cast
      linear_combination (1 / 2 : ℚ) * h1
    rw [mul_one, e]
    exact GlobalTheory.RealFockAction.hasInfExp_mul_of_isOpen_ker (hB.inf τ) hB.de.isOpen
  have hPg : GlobalTheory.ExportSeries.SplitSet B.G.Pg := by
    obtain ⟨P, h1, -, h3⟩ := hB.places.split
    exact h3.mono h1
  refine ⟨⟨hω, hB.frame.vac.2.inf, hg, hB.even, hsig, hB.sigOK, expMu, fun τ => ?_, fun v ε hv => ?_, ⟨_, hB.eta⟩⟩,
    ?_, hV, hW, hB.frame.sdS, hB.frame.sdT, hstd, hB.frame.cartT, hB.frame.vac⟩
  · obtain ⟨a, ha⟩ := expMu τ
    refine ⟨a - s - 1, ?_⟩
    have h3 := GlobalTheory.Mem.HeckeExp.hasInfExp_mul ha (GlobalTheory.Mem.HeckeExp.hasInfExp_inv (hB.eta.2.2.2 τ))
    have e : ((a - s - 1 : ℤ) : ℚ) + (W.rank : ℚ) / 2 = (a : ℚ) + -(1 / 2) := by
      rw [hs]; push_cast; ring
    rw [e]
    exact h3
  · have u1 : GlobalTheory.WeilParts.UnramAt ε (B.mu * 1) := by
      rw [mul_one]
      exact unramAt_mul (unramAt_of_unramOutside hPg hB.unram hv) (unramAt_of_unramOutside hB.de.split hB.de.unram hv)
    exact ⟨u1, unramAt_mul u1 (unramAt_inv (GlobalTheory.AdTh.PairModel.unramAt_of_everywhere hB.eta.2.1 hv.1))⟩
  · have h1 : 0 < W.rank := by rw [hs]; omega
    exact (lt_of_lt_of_le h1 B.hr).ne'
end GlobalTheory.SingleDatum
