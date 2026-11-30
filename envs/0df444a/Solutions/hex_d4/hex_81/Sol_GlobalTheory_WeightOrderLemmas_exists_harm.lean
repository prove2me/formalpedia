-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.exists_harm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:28:15.082507+00:00
-- url     : https://prove2.me/submissions/8327c8ab-a689-4bcc-aef2-26ca0fb34df4

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_ac.hex_c4.Thm_GlobalTheory_WeightOrderLemmas_fock_eq
import Theorems.hex_9b.hex_08.Thm_GlobalTheory_WeightOrderLemmas_fock_symm
import Theorems.hex_f7.hex_d3.Thm_GlobalTheory_WeightOrderLemmas_eq_zero_of_fock
import Theorems.hex_08.hex_2a.Thm_GlobalTheory_WeightOrderLemmas_finite_deg
import Theorems.hex_23.hex_25.Thm_GlobalTheory_WeightOrderLemmas_fock_qf
import Theorems.hex_45.hex_42.Thm_GlobalTheory_WeightOrderLemmas_harm_ideal_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] (x y : ι → κ → σ)
variable {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (φ : K →+* ℂ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (w : σ → ρ) (wx wy : ι → ρ)
    (hx : ∀ i b, w (x i b) = wx i) (hy : ∀ i b, w (y i b) = wy i) {a : ρ → ℕ} {P : MvPolynomial σ K}
    (hP : Deg w a P) : ∃ h, Deg w a h ∧ (∀ i, lp x y i h = 0) ∧ P - h ∈ Ideal.span (Set.range (qf x y K)) := by
  haveI : CharZero K := φ.charZero
  let V := weightedHomogeneousSubmodule K (fun v => (Pi.single (w v) 1 : ρ → ℕ)) a
  haveI : Module.Finite K V := finite_deg w a
  let B : LinearMap.BilinForm K V := (fock σ K).restrict V
  have hB : B.IsRefl := fun u v h => by
    have h' : fock σ K u v = 0 := h
    show fock σ K v u = 0
    rw [fock_symm, h']
  let W : Submodule K V := ((Ideal.span (Set.range (qf x y K))).restrictScalars K).comap V.subtype
  have hH : ∀ h ∈ B.orthogonal W, ∀ i, lp x y i (h : MvPolynomial σ K) = 0 := by
    intro h hh i
    apply eq_zero_of_fock
    intro m
    rw [← fock_qf]
    have hd : Deg w (Finsupp.weight (fun v => (Pi.single (w v) 1 : ρ → ℕ)) m + (Pi.single (wx i) 1 + Pi.single (wy i) 1))
        (monomial m (1 : K) * qf x y K i) := by
      refine IsWeightedHomogeneous.mul (isWeightedHomogeneous_monomial _ _ _ rfl) ?_
      refine IsWeightedHomogeneous.sum _ _ _ fun b _ => ?_
      rw [← hx i b, ← hy i b]
      exact (isWeightedHomogeneous_X _ _ _).mul (isWeightedHomogeneous_X _ _ _)
    by_cases ha : Finsupp.weight (fun v => (Pi.single (w v) 1 : ρ → ℕ)) m + (Pi.single (wx i) 1 + Pi.single (wy i) 1) = a
    · rw [ha] at hd
      have hI : monomial m (1 : K) * qf x y K i ∈ Ideal.span (Set.range (qf x y K)) :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hh ⟨_, hd⟩ hI
    · rw [fock_eq]
      refine Finset.sum_eq_zero fun d hd' => ?_
      have h1 := hd (mem_support_iff.1 hd')
      have h2 : coeff d (h : MvPolynomial σ K) = 0 := by
        by_contra h3
        exact ha (h1.symm.trans (h.2 h3))
      simp [h2]
  have hc : IsCompl W (B.orthogonal W) := by
    rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB, Submodule.disjoint_def]
    intro h h1 h2
    exact Subtype.ext (harm_ideal_zero x y φ h1 (hH h h2))
  have : (⟨P, hP⟩ : V) ∈ W ⊔ B.orthogonal W := by rw [hc.sup_eq_top]; trivial
  obtain ⟨u, hu, h, hh, e⟩ := Submodule.mem_sup.1 this
  refine ⟨h, h.2, hH h hh, ?_⟩
  have e' : (u : MvPolynomial σ K) + h = P := congrArg Subtype.val e
  rw [← e', add_sub_cancel_right]
  exact hu
end GlobalTheory.WeightOrderLemmas
