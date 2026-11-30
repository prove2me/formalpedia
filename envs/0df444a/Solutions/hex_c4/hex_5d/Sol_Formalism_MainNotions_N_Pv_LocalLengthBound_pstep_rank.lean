-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.pstep_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:39:23.143688+00:00
-- url     : https://prove2.me/submissions/7a4758a4-5225-439a-ba79-2dc0c202c052

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Theorems.hex_e1.hex_36.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_zeroSub_coe
import Theorems.hex_c7.hex_83.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_zeroSub_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] {LL : Type} [Field LL] [Algebra O LL]
    [IsFractionRing O LL] [Module.Finite O FF] {U : Type} [AddCommGroup U] [Module LL U]
    (A : Submodule O FF) (φ : ↥A →+ U)
    (hφ : ∀ (c : O) (x : ↥A), φ (c • x) = algebraMap O LL c • φ x) {lenO : ℕ∞} {m : ℕ} {c : ℝ}
    (hm : finrank LL ↥(Submodule.span LL (Set.range φ)) ≤ m) :
    PStep lenO m c A (zeroSub A φ hφ) True := by
  classical
  set K := zeroSubA A φ hφ with hK
  refine ⟨zeroSub_le A φ hφ, ↥A ⧸ K, inferInstance, inferInstance, K.mkQ, fun x => ?_, fun _ => ?_,
    fun h => (h trivial).elim⟩
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_zeroSub_coe]
    rfl

  haveI : IsNoetherian O FF := isNoetherian_of_isNoetherianRing_of_finite O FF
  haveI : Module.Finite O ↥A := Module.IsNoetherian.finite O ↥A
  haveI : Module.Finite O (↥A ⧸ K) := Module.Finite.quotient O K

  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  haveI : NoZeroSMulDivisors O (↥A ⧸ K) := by
    refine ⟨fun {a q} h => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rw [Submodule.Quotient.mk_eq_zero]
      change φ (a • x) = 0 at h
      change φ x = 0
      rw [hφ] at h
      have ha' : algebraMap O LL a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
      exact (smul_eq_zero.1 h).resolve_left ha'
  haveI : Module.Free O (↥A ⧸ K) := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex O (↥A ⧸ K)
  let bQ : Basis ι O (↥A ⧸ K) := Module.Free.chooseBasis O (↥A ⧸ K)

  have hrep : ∀ i, ∃ x : ↥A, K.mkQ x = bQ i := fun i => Submodule.Quotient.mk_surjective K (bQ i)
  choose xr hxr using hrep
  let u : ι → U := fun i => φ (xr i)
  have hu : LinearIndependent LL u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      (Finset.univ.image g)
    have hint : ∀ j, ∃ a : O, algebraMap O LL a = (d : O) • g j := by
      intro j
      obtain ⟨a, ha⟩ := hd (g j) (Finset.mem_image_of_mem g (Finset.mem_univ j))
      exact ⟨a, ha⟩
    choose a ha using hint
    have hsum : φ (∑ j, a j • xr j) = 0 := by
      rw [map_sum]
      simp only [hφ, ha]
      simp only [Algebra.smul_def, mul_smul]
      rw [← Finset.smul_sum]
      change algebraMap O LL (d : O) • ∑ j, g j • u j = 0
      rw [hg, smul_zero]
    have hQ : ∑ j, a j • bQ j = 0 := by
      have : K.mkQ (∑ j, a j • xr j) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hsum
      rw [map_sum] at this
      simpa [hxr] using this
    have hai : a i = 0 := (Fintype.linearIndependent_iff.1 bQ.linearIndependent) a hQ i
    have hd0 : algebraMap O LL (d : O) ≠ 0 := by
      intro h0
      have : (d : O) = 0 := hinj (by rw [h0, map_zero])
      exact nonZeroDivisors.coe_ne_zero d this
    have := ha i
    rw [hai, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hd0

  obtain ⟨gA, hgA⟩ := (Module.Finite.fg_top (R := O) (M := ↥A))
  have hspan : Submodule.span LL (Set.range φ) ≤ Submodule.span LL (φ '' (gA : Set ↥A)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span O (gA : Set ↥A) := by rw [hgA]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [hφ]; exact Submodule.smul_mem _ _ hy
  haveI : FiniteDimensional LL ↥(Submodule.span LL (φ '' (gA : Set ↥A))) :=
    FiniteDimensional.span_of_finite LL (gA.finite_toSet.image φ)
  haveI : FiniteDimensional LL ↥(Submodule.span LL (Set.range φ)) :=
    Submodule.finiteDimensional_of_le hspan
  let u' : ι → ↥(Submodule.span LL (Set.range φ)) := fun i =>
    ⟨u i, Submodule.subset_span ⟨xr i, rfl⟩⟩
  have hu' : LinearIndependent LL u' :=
    LinearIndependent.of_comp (Submodule.span LL (Set.range φ)).subtype hu
  have hcard : Fintype.card ι ≤ m := (hu'.fintype_card_le_finrank).trans hm
  refine ⟨Finset.univ.image bQ, Finset.card_image_le.trans (by simpa using hcard), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact bQ.span_eq
end Formalism.MainNotions.N.Pv.LocalLengthBound
