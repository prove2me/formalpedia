-- Prove2me | solution 1 for GlobalTheory.IntTateTop.tateH2OAt_of_fund
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:00:32.083608+00:00
-- url     : https://prove2.me/submissions/8687597d-36b9-45f9-9a23-d811ceeb0f42

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_26.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundary
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalTwoCocycleOfLocalTateDualityStatement
import Definitions.hex_3f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2Top
import Theorems.hex_08.hex_5a.Thm_GlobalTheory_IntTateTop_int_span
import Theorems.hex_77.hex_34.Thm_GlobalTheory_IntTateTop_int_inj
import Theorems.hex_bf.hex_21.Thm_GlobalTheory_IntTateTop_nonempty_quot_equiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_3d.hex_86.Thm_GlobalTheory_GenSpan_gen_zmod
import Theorems.hex_39.hex_7a.Thm_GlobalTheory_PadicH2Separated_continuous_of_reductions
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
noncomputable section
open GlobalTheory GlobalTheory.IntTateTop
open GlobalTheory.TateTop Formalism.BasicNotions.Loc GlobalTheory.PadicH2Separated
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.IntTateTop
theorem _root_.solution (P : LocPrime l) (K Lf : FinExt l) [CompactSpace ↥(GK K)]
    (χ : ↥(GK K) →* ℤ_[l]ˣ) (c : ↥(GK K) × ↥(GK K) → ℤ_[l])
    (hχc : Continuous (fun g => (χ g : ℤ_[l])))
    (hχ : ∀ g, ((χ g : ℤ_[l]) : ℚ_[l]) = (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]))
    (hgen : ∀ r, Gen χ r c)
    (hfin : ∀ r : ℕ, 0 < r → Finite (ReciprocityTheory.Gal.H1 (ReciprocityTheory.Gal.charRep
      ((Units.map (PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r)).toMonoidHom).comp χ)))) :
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.TateDualityH2Integral (P.PD K) ↥Lf.1 ↥(OL Lf) := by
  classical
  haveI : FiniteDimensional ℚ_[l] ↥Lf.1 := Lf.2
  haveI : IsIntegralClosure ↥(OL Lf) ℤ_[l] ↥Lf.1 := integralClosure.isIntegralClosure _ _
  haveI : FaithfulSMul ℤ_[l] ↥Lf.1 := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] ↥Lf.1]
    exact (algebraMap ℚ_[l] ↥Lf.1).injective.comp (IsFractionRing.injective ℤ_[l] ℚ_[l])
  haveI : Module.Finite ℤ_[l] ↥(OL Lf) := IsIntegralClosure.finite ℤ_[l] ℚ_[l] ↥Lf.1 _
  haveI : Module.Free ℤ_[l] ↥(OL Lf) := IsIntegralClosure.module_free ℤ_[l] ℚ_[l] ↥Lf.1 _
  haveI := IsIntegralClosure.isLocalization ℤ_[l] ℚ_[l] ↥Lf.1 ↥(OL Lf)
  let b := Module.finBasis ℤ_[l] ↥(OL Lf)
  let bL := b.localizationLocalization ℚ_[l] (nonZeroDivisors ℤ_[l]) ↥Lf.1
  let ι : ↥(OL Lf) →+* ↥Lf.1 := algebraMap _ _
  have hι : Function.Injective ι := Subtype.val_injective
  have hrepr : ∀ (o : ↥(OL Lf)) j, bL.repr (ι o) j = ((b.repr o j : ℤ_[l]) : ℚ_[l]) := fun o j =>
    Module.Basis.localizationLocalization_repr_algebraMap _ _ _ _ o j
  have hsm : ∀ (x : ℤ_[l]) (o : ↥(OL Lf)), ι (x • o) = algebraMap ℚ_[l] ↥Lf.1 (x : ℚ_[l]) * ι o := by
    intro x o
    rw [Algebra.smul_def, map_mul]
    congr 1
    try rw [← IsScalarTower.algebraMap_apply ℤ_[l] ↥(OL Lf) ↥Lf.1]
    try rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥Lf.1]
    try rfl
  have hcyc : ∀ g (o : ↥(OL Lf)), ((cycLL (P.PD K) ↥Lf.1 g : (↥Lf.1)ˣ) : ↥Lf.1) * ι o =
      ι ((χ g : ℤ_[l]) • o) := by
    intro g o
    rw [hsm, hχ]
    rfl
  have hAlg : Continuous (algebraMap ℚ_[l] ↥Lf.1) :=
    LinearMap.continuous_of_finiteDimensional (Algebra.linearMap ℚ_[l] ↥Lf.1)
  have hcZ : Continuous (fun x : ℤ_[l] => (x : ℚ_[l])) := (PadicInt.isOpenEmbedding_coe (p := l)).continuous
  have hcoord : ∀ {X : Type} [TopologicalSpace X] (f : X → ↥Lf.1) (fO : X → ↥(OL Lf)),
      Continuous f → (∀ x, ι (fO x) = f x) → ∀ j, Continuous fun x => b.equivFun (fO x) j := by
    intro X _ f fO hf hfO j
    apply (PadicInt.isOpenEmbedding_coe (p := l)).isEmbedding.continuous_iff.2
    have e : (fun x => ((b.equivFun (fO x) j : ℤ_[l]) : ℚ_[l])) = fun x => bL.coord j (f x) := by
      funext x
      rw [Module.Basis.coord_apply, ← hfO x, hrepr, Module.Basis.equivFun_apply]
    show Continuous (fun x => ((b.equivFun (fO x) j : ℤ_[l]) : ℚ_[l]))
    rw [e]
    exact (LinearMap.continuous_of_finiteDimensional (bL.coord j)).comp hf
  have hrec : ∀ {X : Type} [TopologicalSpace X] (F : Fin (Module.finrank ℤ_[l] ↥(OL Lf)) → X → ℤ_[l]),
      (∀ j, Continuous (F j)) → Continuous fun x => ι (b.equivFun.symm (fun j => F j x)) := by
    intro X _ F hF
    simp only [Module.Basis.equivFun_symm_apply, map_sum, hsm]
    exact continuous_finset_sum _ fun j _ => ((hAlg.comp (hcZ.comp (hF j))).mul continuous_const)
  have hd1 : ∀ (f : ↥(GK K) → ↥Lf.1) g h, ReciprocityTheory.Def.d1 (Formalism.WeaklyAdmissibleFiltrations.charRep (cycLL (P.PD K) ↥Lf.1)) f (g, h) =
      ((cycLL (P.PD K) ↥Lf.1 g : (↥Lf.1)ˣ) : ↥Lf.1) * f h - f (g * h) + f g := by
    intro f g h
    simp [ReciprocityTheory.Def.d1, Formalism.WeaklyAdmissibleFiltrations.charRep]
  have hd2 : ∀ (z : ↥(GK K) × ↥(GK K) → ↥Lf.1) g h k,
      ReciprocityTheory.Def.d2 (Formalism.WeaklyAdmissibleFiltrations.charRep (cycLL (P.PD K) ↥Lf.1)) z (g, h, k) =
      ((cycLL (P.PD K) ↥Lf.1 g : (↥Lf.1)ˣ) : ↥Lf.1) * z (h, k) - z (g * h, k) + z (g, h * k) - z (g, h) := by
    intro z g h k
    simp [ReciprocityTheory.Def.d2, Formalism.WeaklyAdmissibleFiltrations.charRep]

  let cO : ↥(GK K) × ↥(GK K) → ↥(OL Lf) := fun p => (c p : ℤ_[l]) • (1 : ↥(OL Lf))
  have hG := fun r => GlobalTheory.GenSpan.gen_zmod (hgen r)
  have hcc : Continuous c := continuous_of_reductions c fun s => (hG (s + 1)).1.1.continuous
  have hcoc : ∀ g h k, (χ g : ℤ_[l]) * c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) = 0 := by
    intro g h k
    rw [← PadicInt.ext_of_toZModPow]
    intro n
    simpa only [map_sub, map_add, map_mul, map_zero] using (hG n).1.2 g h k
  have hcOc : Continuous fun p => ι (cO p) := by
    simp only [cO, hsm, map_one, mul_one]
    exact hAlg.comp (hcZ.comp hcc)
  have hz0 : (fun p => ι (cO p)) ∈ Formalism.MainNotions.TruncatedSeriesCountingIdentities.twoCocyclesTwist (P.PD K) ↥Lf.1 ↥(OL Lf) := by
    refine ⟨⟨hcOc, fun p => ⟨cO p, rfl⟩⟩, ?_⟩
    show ReciprocityTheory.Def.d2 _ _ = 0
    funext ⟨g, h, k⟩
    rw [hd2]
    simp only [hcyc, ← map_sub, ← map_add, Pi.zero_apply, cO, smul_smul, ← sub_smul, ← add_smul]
    rw [hcoc, zero_smul, map_zero]
  let z0 : ↥(Formalism.MainNotions.TruncatedSeriesCountingIdentities.twoCocyclesTwist (P.PD K) ↥Lf.1 ↥(OL Lf)) := ⟨_, hz0⟩
  have haz0 : ∀ (a : ↥(OL Lf)) p, (a • z0 : ↥(Formalism.MainNotions.TruncatedSeriesCountingIdentities.twoCocyclesTwist (P.PD K) ↥Lf.1 ↥(OL Lf))).1 p =
      ι ((c p : ℤ_[l]) • a) := by
    intro a p
    show a • ι (cO p) = _
    rw [Algebra.smul_def, ← map_mul]
    simp only [cO, mul_smul_comm, mul_one]
    rfl
  unfold Formalism.MainNotions.TruncatedSeriesCountingIdentities.TateDualityH2Integral
  refine nonempty_quot_equiv _ z0 (fun a ha => ?_) (fun z => ?_)
  ·
    obtain ⟨f, ⟨hfc, hfO⟩, hfd⟩ := ha
    choose fO hfO' using hfO
    have e : ∀ g h, (χ g : ℤ_[l]) • fO h - fO (g * h) + fO g = (c (g, h) : ℤ_[l]) • a := by
      intro g h
      apply hι
      have e1 := congrFun hfd (g, h)
      simp only [LinearMap.restrictScalars_apply, Submodule.subtype_apply] at e1
      rw [hd1, haz0] at e1
      rw [map_add, map_sub, ← hcyc, hfO', hfO', hfO', ← e1]
    have hx : ∀ j, b.equivFun a j = 0 := by
      intro j
      refine int_inj χ c hgen (b.equivFun a j) (fun g => b.equivFun (fO g) j)
        (hcoord f fO hfc hfO' j) fun g h => ?_
      have e2 := congrArg (fun o => b.equivFun o j) (e g h)
      simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at e2
      rw [e2, mul_comm]
    exact b.equivFun.injective (by funext j; rw [hx j, map_zero]; rfl)
  ·
    obtain ⟨⟨hzc, hzO⟩, hzd⟩ := z.2
    choose zO hzO' using hzO
    have hzd' : ∀ g h k, (χ g : ℤ_[l]) • zO (h, k) - zO (g * h, k) + zO (g, h * k) - zO (g, h) = 0 := by
      intro g h k
      apply hι
      have e1 := congrFun (LinearMap.mem_ker.1 hzd) (g, h, k)
      rw [hd2] at e1
      rw [map_sub, map_add, map_sub, ← hcyc, hzO', hzO', hzO', hzO', map_zero]
      exact e1
    have hspan := fun j => int_span χ c hχc hgen hfin (fun p => b.equivFun (zO p) j)
      (hcoord _ zO hzc hzO' j) fun g h k => by
        have e2 := congrArg (fun o => b.equivFun o j) (hzd' g h k)
        simpa only [map_add, map_sub, map_smul, map_zero, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using e2
    choose X F hF hXF using hspan
    let a : ↥(OL Lf) := b.equivFun.symm X
    let FO : ↥(GK K) → ↥(OL Lf) := fun g => b.equivFun.symm (fun j => F j g)
    refine ⟨a, fun g => ι (FO g), ⟨hrec F hF, fun g => ⟨FO g, rfl⟩⟩, ?_⟩
    funext ⟨g, h⟩
    have hcalc : (χ g : ℤ_[l]) • FO h - FO (g * h) + FO g = zO (g, h) - (c (g, h) : ℤ_[l]) • a := by
      apply b.equivFun.injective
      funext j
      simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        FO, a, LinearEquiv.apply_symm_apply]
      rw [hXF j g h, mul_comm]
    have hcalc' := congrArg ι hcalc
    rw [map_add, map_sub, map_sub, ← hcyc, hzO' (g, h), ← haz0 a (g, h)] at hcalc'
    refine (hd1 _ g h).trans (hcalc'.trans ?_)
    rfl
end GlobalTheory.IntTateTop
