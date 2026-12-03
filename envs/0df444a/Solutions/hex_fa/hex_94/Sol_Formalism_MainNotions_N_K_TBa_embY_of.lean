-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.embY_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T19:01:24.200887+00:00
-- url     : https://prove2.me/submissions/931f67e5-bdae-4701-be8c-63547a89251b

import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_89.hex_e8.Def_Formalism_AdmissibleDesigns_TwistedTargetOfInputs
import Theorems.hex_86.hex_60.Thm_Formalism_MainNotions_N_K_TBa_jK_mk
import Theorems.hex_00.hex_42.Thm_Formalism_MainNotions_N_K_TBa_jK_equiv
import Theorems.hex_a4.hex_21.Thm_Formalism_MainNotions_N_K_TBa_embY_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5d.hex_e5.Thm_Formalism_MainNotions_N_KHf_liftK_mkK
import Theorems.hex_81.hex_28.Thm_Formalism_MainNotions_N_KHf_locRep_mkK
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] {LL : Type} [Field LL]
    {O : Type} [CommRing O] [IsDomain O] {e : FractionRing O ≃+* LL}
    {A T' GG : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group GG]
    (r : GG →* A) (χ : GG →* T'ˣ) (E : A) (Dw : Subgroup GG) (eG : ↥Dw ≃* G)
variable [TopologicalSpace LL]
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution [NoZeroSMulDivisors O A] {ιx : Type} {k mA : ℕ} (Ms : ιx → G →* Matrix (Fin k) (Fin k) LL)
    (xsA : Fin mA → ιx) (φA : TrV e (MK (O := O) A) →ₗ[LL] (Fin mA → Fin k → LL)) (hφA : Function.Injective φA)
    (heqA : ∀ g v, φA (aVG (e := e) r χ Dw eG g v) = fun a => (Ms (xsA a) g).mulVec (φA v a))
    (x₀ : ιx) (v₀ : Fin k → LL) (hv₀ : v₀ ≠ 0) (hfix : ∀ g, (Ms x₀ g).mulVec v₀ = v₀) :
    Function.Injective (embY r χ E v₀ φA) ∧
      ∀ g v, embY r χ E v₀ φA (ytVG (e := e) r χ E Dw eG g v) =
        fun a => (Ms ((Fin.cons x₀ xsA : Fin (mA + 1) → ιx) a) g).mulVec (embY r χ E v₀ φA v a) := by

  have hsnd : ∀ h : GG,
      (liftK (V := FractionRing O) (Algebra.linearMap O (FractionRing O) ∘ₗ LinearMap.snd O ↥(Ymod r χ E) O)).comp
          (locRep (ytRep O r χ E) h) =
        liftK (V := FractionRing O) (Algebra.linearMap O (FractionRing O) ∘ₗ LinearMap.snd O ↥(Ymod r χ E) O) := by
    intro h
    refine IsLocalizedModule.ext (S := nonZeroDivisors O) (f := mkK (O := O) (M := ↥(Ymod r χ E) × O)) ?_ ?_
    · exact fun s => isUnit_end s
    · apply LinearMap.ext
      intro m
      simp only [LinearMap.comp_apply, locRep_mkK, liftK_mkK]
      all_goals rfl
  have hpY : ∀ g v, pY e ↥(Ymod r χ E) (ytVG (e := e) r χ E Dw eG g v) = pY e ↥(Ymod r χ E) v := by
    intro g v
    exact congrArg (eLin e) (LinearMap.congr_fun (hsnd ((eG.symm g : Dw) : GG)) v)
  have hjK : ∀ g v, trL e (jK r χ E) (ytVG (e := e) r χ E Dw eG g v) =
      aVG (e := e) r χ Dw eG g (trL e (jK r χ E) v) := by
    intro g v
    exact jK_equiv r χ E ((eG.symm g : Dw) : GG) v

  have hker : ∀ v : MK (O := O) (↥(Ymod r χ E) × O), jK r χ E v = 0 →
      liftK (V := FractionRing O) (Algebra.linearMap O (FractionRing O) ∘ₗ LinearMap.snd O ↥(Ymod r χ E) O) v = 0 →
      v = 0 := by
    intro v h1 h2
    obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (S := nonZeroDivisors O)
      (f := mkK (O := O) (M := ↥(Ymod r χ E) × O)) v
    simp only at hs
    rw [Submonoid.smul_def] at hs
    have hm2 : m.2 = 0 := by
      have h3 := congrArg (liftK (V := FractionRing O)
        (Algebra.linearMap O (FractionRing O) ∘ₗ LinearMap.snd O ↥(Ymod r χ E) O)) hs
      rw [map_smul, h2, smul_zero, liftK_mkK] at h3
      have h' : algebraMap O (FractionRing O) m.2 = 0 := by simpa using h3.symm
      exact (IsFractionRing.injective O (FractionRing O)) (h'.trans (map_zero _).symm)
    have hm1 : j1 r χ E m = 0 := by
      have h3 := congrArg (jK r χ E) hs
      rw [map_smul, h1, smul_zero, jK_mk] at h3
      obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff (S := nonZeroDivisors O)
        (f := mkK (O := O) (M := A))).1 h3.symm
      rw [Submonoid.smul_def] at ht
      exact (smul_eq_zero.1 ht).resolve_left (nonZeroDivisors.coe_ne_zero t)
    have hm : m = 0 := by
      rcases m with ⟨y, c⟩
      simp only at hm2
      subst hm2
      have hy : (y : A) = 0 := by simpa [j1, ytEmb] using hm1
      exact Prod.ext (Submodule.coe_eq_zero.1 hy) rfl
    rw [hm, map_zero] at hs
    have hu := (Module.End.isUnit_iff _).1 (isUnit_end (V := MK (O := O) (↥(Ymod r χ E) × O)) s)
    apply hu.1
    rw [Module.algebraMap_end_apply, map_zero]
    exact hs
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [embY_apply] at hv
    have hp : pY e ↥(Ymod r χ E) v = 0 := by
      have h0 := congrFun hv 0
      simp only [Fin.cons_zero, Pi.zero_apply] at h0
      exact (smul_eq_zero.1 h0).resolve_right hv₀
    have hj : trL e (jK r χ E) v = 0 := by
      apply hφA
      rw [map_zero]
      funext a
      have h0 := congrFun hv a.succ
      simpa only [Fin.cons_succ, Pi.zero_apply] using h0
    have hp' : e (liftK (V := FractionRing O)
        (Algebra.linearMap O (FractionRing O) ∘ₗ LinearMap.snd O ↥(Ymod r χ E) O) v) = 0 := hp
    exact hker v hj ((map_eq_zero_iff e e.injective).1 hp')
  · intro g v
    funext a
    rw [embY_apply, embY_apply]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      rw [hpY, Matrix.mulVec_smul, hfix]
    · simp only [Fin.cons_succ]
      rw [hjK, heqA]
end Formalism.MainNotions.N.K.TBa
