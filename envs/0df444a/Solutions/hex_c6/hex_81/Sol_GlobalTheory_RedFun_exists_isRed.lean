-- Prove2me | solution 1 for GlobalTheory.RedFun.exists_isRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:50.689388+00:00
-- url     : https://prove2.me/submissions/9ac74be2-79a5-4425-bba9-bc16f2abe62d

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModuleGeneratorReductionStatement
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurentStatement
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstantStatement
import Definitions.hex_7e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZeroStatement
import Definitions.hex_c7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelInverseFibreProductLatticesStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientsClosedSubQuotSumStatement
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
import Definitions.hex_21.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurentStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionMapPi0Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAndKernelOfLetterImageTensorStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFramesStatement
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrameOfTorsionInvariantsStatement
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_RedFun_letE_mul_self
import Theorems.hex_8a.hex_22.Thm_GlobalTheory_RedFun_letE_mul_ne
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_RedFun_sum_letE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_9f.hex_7c.Thm_GlobalTheory_RedFun_rE_O
import Theorems.hex_85.hex_bb.Thm_GlobalTheory_T_exists_ringHom_of_idempotent_surjective_family
import Theorems.hex_b1.hex_68.Thm_GlobalTheory_T_exists_wachModule_generator_reduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA) {k : Type} [Field k] [Algebra O k]
    {Rk : Type} [CommRing Rk] [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk] (ρ : RW →ₐ[O] Rk)
namespace GlobalTheory.RedFun
theorem _root_.solution [NeZero n] (lam : O) (h1 : Function.Surjective (algebraMap O k))
    (h2 : ∀ x, algebraMap O k x = 0 ↔ lam ∣ x) (h3 : algebraMap O LL lam ≠ 0) (hp : ((PD.p : ℕ) : k) = 0)
    (h4 : ∀ i, eps E ρ i ≠ 0) : ∃ κ : k⸨X⸩ →+* Rk, IsRed E ρ (k := k) lam κ := by
  obtain ⟨p, p1, p2, p3⟩ := GlobalTheory.T.exists_wachModule_generator_reduction W lam h1 h2 hp
  obtain ⟨κ, hκ⟩ := GlobalTheory.T.exists_ringHom_of_idempotent_surjective_family (ZMod n) W.EE k⸨X⸩ Rk (fun i => algebraMap (LetA O n) W.EE (letE i))
    (fun i => by rw [← map_mul, letE_mul_self]) (fun i j h => by rw [← map_mul, letE_mul_ne h, map_zero])
    (by rw [← map_sum, sum_letE, map_one]) p (rE E ρ) p2 (fun i x hx => by
      obtain ⟨e', he'⟩ := p3 i x hx
      rw [← map_mul, he', map_mul, rE_O (k := k), (h2 lam).2 dvd_rfl, map_zero, zero_mul])
  refine ⟨κ, h1, h2, h3, h4, fun i c => ?_, fun i e => ⟨p i e, (hκ i e).symm⟩, fun i e he => ?_, fun i c => ?_⟩
  · obtain ⟨e, rfl⟩ := p2 i c
    exact ⟨e, hκ i e⟩
  · refine p3 i e ?_
    by_contra hne
    have hu : IsUnit (κ (p i e)) := (IsUnit.mk0 _ hne).map κ
    exact h4 i (hu.mul_left_eq_zero.1 ((hκ i e).trans he))
  · rw [← p1]; exact (hκ i _).symm
end GlobalTheory.RedFun
