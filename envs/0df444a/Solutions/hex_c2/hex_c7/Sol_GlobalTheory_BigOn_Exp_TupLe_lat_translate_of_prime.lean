-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TupLe.lat_translate_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T13:18:22.850911+00:00
-- url     : https://prove2.me/submissions/20ee58ea-4e84-4536-921e-6c85c777ef15

import Mathlib
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_51.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentRowsMap
import Definitions.hex_67.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedThetaGeneratorEqClassSumIntegralForm
import Definitions.hex_84.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefLatLeTranslateSplitPlacesPrimeToL
import Definitions.hex_b5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitSupportedRepFiniteUnitaryClass
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRing
import Definitions.hex_07.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesTranslationLatticeBoundedNorm
import Definitions.hex_cf.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdelicPointLatticeIsLattice
import Definitions.hex_c7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylLatticeExistsNatPowSmulMem
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Definitions.hex_81.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTranslatedDatumAtTranslatedClass
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Theorems.hex_54.hex_40.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_pow_mem
import Theorems.hex_a6.hex_4f.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_pow_mem
import Theorems.hex_d3.hex_68.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_pow_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_af.hex_02.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_pow_mem
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_74.hex_ac.Thm_GlobalTheory_ExportSeries_mem_harmLat
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_24.hex_ea.Thm_GlobalTheory_LatCmpQ_latAt_translate_bounded
import Theorems.hex_61.hex_27.Thm_GlobalTheory_LatFull_latAt_isLattice
import Theorems.hex_70.hex_0f.Thm_GlobalTheory_LatTranslate_coefLatFn_transfer
import Theorems.hex_6f.hex_ab.Thm_GlobalTheory_LatTranslate_normProd_ne_zero
import Theorems.hex_b6.hex_c9.Thm_GlobalTheory_NabScale_nabAtr_smul_pow_mem
import Theorems.hex_9e.hex_f7.Thm_GlobalTheory_NormUnit_coprime_absNorm
import Theorems.hex_f9.hex_3b.Thm_GlobalTheory_NormUnit_isUnit_natCast_of_coprime
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff ser)
open GlobalTheory.FlatVecSum (princ)
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt eExt incl)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TupLe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ρ : Setup D.ntw} (hρ : ρ.Good) (i : D.ntw.Tw) (j : Fin D.R.m) (b : Bool)
include hρ
namespace GlobalTheory.BigOn.Exp.TupLe
theorem _root_.solution {Q : Finset (Pl D.host.E)} (hS : SplitSet Q) (hl : ∀ P ∈ Q, ((D.ntw.l i : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal)
    {h hQ : GA D (Vc D j)} (hsupp : SuppAt (idem Q) (Vc D j) hQ) {P} (hP : P ∈ ρ.lat i j b (ρ.eO i b).range h) :
    P ∈ ρ.lat i j b (ρ.eO i b).range (h * hQ) := by
  unfold GlobalTheory.SeriesTie.Setup.lat GlobalTheory.ExportSeries.Base.coefLat at *
  rw [GlobalTheory.ExportSeries.mem_harmLat] at *
  refine ⟨hP.1, ?_⟩
  obtain ⟨c, h1, h2⟩ := GlobalTheory.LatCmpQ.latAt_translate_bounded D ρ hρ i j b Q h hQ hS hsupp
  have hN0 : normProd Q ^ c ≠ 0 := pow_ne_zero _ (GlobalTheory.LatTranslate.normProd_ne_zero Q)
  obtain ⟨a, ha⟩ := GlobalTheory.NabScale.nabAtr_smul_pow_mem _ _ _ _ (labLL0 D) (ρ.B i j b).w.lam _ _ (normProd Q ^ c) hN0
    (GlobalTheory.LatFull.latAt_isLattice D ρ hρ i j b h) (GlobalTheory.LatFull.latAt_isLattice D ρ hρ i j b (h * hQ)) h1 h2
  have hu : ((normProd Q : ℕ) : ℂ)⁻¹ ∈ (ρ.eO i b).range := by
    have hcop : Nat.Coprime (D.ntw.l i) (normProd Q) :=
      Nat.Coprime.prod_right fun P hP => GlobalTheory.NormUnit.coprime_absNorm _ (D.ntw.lPrime i).out P (hl P hP)
    obtain ⟨u, hu⟩ := GlobalTheory.NormUnit.isUnit_natCast_of_coprime (D.ntw.O_l i) hcop
    refine ⟨(u⁻¹ : (D.ntw.O i)ˣ), ?_⟩
    have h1 : ρ.eO i b (u : D.ntw.O i) = ((normProd Q : ℕ) : ℂ) := by rw [hu, map_natCast]
    rw [← h1]
    exact map_units_inv (ρ.eO i b) u
  have hinv : (((normProd Q ^ c) ^ a : ℕ) : ℂ)⁻¹ ∈ (ρ.eO i b).range := by
    rw [Nat.cast_pow, Nat.cast_pow, ← inv_pow, ← inv_pow]
    exact Subring.pow_mem _ (Subring.pow_mem _ hu _) _
  refine GlobalTheory.LatTranslate.coefLatFn_transfer (Formalism.L2.Host.embLL0 D) (labLL0 D) (ρ.B i j b).w.lam le_rfl
    ((normProd Q ^ c) ^ a) (pow_ne_zero _ hN0) hinv (fun F hF => ?_) hP.2
  have := ha F hF
  rwa [Nat.cast_pow (α := ↥D.LL0) (normProd Q ^ c) a]
end GlobalTheory.BigOn.Exp.TupLe
