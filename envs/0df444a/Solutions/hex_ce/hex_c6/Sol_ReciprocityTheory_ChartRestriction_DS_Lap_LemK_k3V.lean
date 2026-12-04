-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k3V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:54:30.750443+00:00
-- url     : https://prove2.me/submissions/752acad2-2b33-4c02-9799-f1b5efb1e58c

import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Definitions.hex_a9.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K1V
import Definitions.hex_90.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K2V
import Definitions.hex_b9.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SingleSmulFin
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_19.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SchmidCas
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_6e.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ThreeAddLeGapBound
import Theorems.hex_21.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_shifted_weight_parameter
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8e.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aeval_tensorAction_comm
import Theorems.hex_30.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_casimirValue_add_single
import Theorems.hex_ba.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_casimir_map_intertwiner
import Theorems.hex_dd.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_cone_norm
import Theorems.hex_e9.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eigenTensorSpace_stable
import Theorems.hex_30.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_entry_bounds_of_partialSum
import Theorems.hex_1e.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_kIrreducible_highestWeight
import Theorems.hex_6c.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_finiteDimensional_pi_submodule
import Theorems.hex_aa.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_gen_statement
import Theorems.hex_ec.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generated_eigenspace_annihilate
import Theorems.hex_6e.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_highestWeight_dominant
import Theorems.hex_46.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k1V
import Theorems.hex_0e.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k2V
import Theorems.hex_e7.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lagrangeFactor_eval_ne_zero_of_injective
import Theorems.hex_c4.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lagrange_mem_eigenTensorSpace
import Theorems.hex_1b.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lagrange_mem_generated
import Theorems.hex_7d.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lagrange_on_eigenTensorSpace
import Theorems.hex_0a.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_le_generatedSubmodule
import Theorems.hex_41.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_shift_inv
import Theorems.hex_1a.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_eigenTensorSpace_gen_iff
import Theorems.hex_ef.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_root_nonneg
import Theorems.hex_f3.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_sub
import Theorems.hex_48.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_succ_alt
import Theorems.hex_fd.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_rootCone_entry_int
import Theorems.hex_90.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_schmid_casimir
import Theorems.hex_cf.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tens_statement
import Theorems.hex_fd.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tensorAction_ofLp
import Theorems.hex_f3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_unitWeightSum_finset_sum
import Theorems.hex_0b.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_unitWeightSum_sub
import Theorems.hex_06.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Wm_kStable
import Theorems.hex_46.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Wm_khw
import Theorems.hex_72.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Wm_le_ncV
import Theorems.hex_e1.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_bAct_isKUnitary
import Theorems.hex_84.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_genSub
import Theorems.hex_21.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_ncV
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_49.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_kirrPs_le
import Theorems.hex_ae.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_lift_khw
import Theorems.hex_57.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_mem_V_of_mem_ncV
import Theorems.hex_f6.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_phi_bAct
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_5f.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_sch_phi_one_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) : QuotientHighestWeightTensorStandard n := by
  intro ε lam h H _ _ _ σ D E V s N _ _ EN φ x hσ hD hV hc hVK hint hmono hGL hp hq hmono' hEN hUN
    hφ hx hφx
  classical
  have hE : IsGlRep E := hD.glRep
  have hKD : IsKUnitary ε E := isKUnitary_of_isInfUnitary (isInfUnitary_of_isDerivedOn hσ hD)
  have hKN : IsKUnitary ε EN := isKUnitary_of_isInfUnitary hUN
  have hK1 := k1V n ε lam h H σ D E V hσ hD hV hc hVK hint hmono hGL hp hq
  have hK2 := (k2V n ε lam h H σ D E V s hσ hD hV hc hVK hint hmono hGL hp hq).1
  have hgen := (gen_statement n ε D E V hE hV.2.1).1
  have hT := tens_statement n D E hE
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = Xs (eeV E) (genSub E V) (thV lam s) := ⟨_, rfl⟩
  have hX0mem : ∀ f, f ∈ X0 ↔ (∀ c, f c ∈ genSub E V) ∧ eeV E f = ((thV lam s : ℝ) : ℂ) • f := by
    intro f; rw [hX0]; exact mem_eigenTensorSpace_gen_iff
  have hX0st : ∀ a b f, f ∈ X0 → tensV E a b f ∈ X0 := by
    rw [hX0]; exact fun a b f hf => eigenTensorSpace_stable hE a b hf
  rw [← hX0] at hx hK2
  obtain ⟨P, hP⟩ : ∃ P : Module.End ℂ (Fin n → D), P = aeval (eeV E) (k3bP (thV lam) s) := ⟨_, rfl⟩
  have hPcomm : ∀ a b f, P (tensV E a b f) = tensV E a b (P f) := by
    rw [hP]; exact fun a b f => aeval_tensorAction_comm hE _ a b f
  have hPmem : ∀ f : Fin n → D, (∀ c, f c ∈ genSub E V) → ∀ c, P f c ∈ genSub E V := by
    rw [hP]; exact fun f hf => lagrange_mem_generated _ hf
  have hPX : ∀ f : Fin n → D, (∀ c, f c ∈ genSub E V) → P f ∈ X0 := by
    rw [hP, hX0]; exact fun f hf => lagrange_mem_eigenTensorSpace hK1 s hf
  have hPon : ∀ y ∈ X0, P y = (k3bP (thV lam) s).eval ((thV lam s : ℝ) : ℂ) • y := by
    rw [hP, hX0]; exact fun y hy => lagrange_on_eigenTensorSpace _ s hy
  have hθinj : Function.Injective (thV lam) := fun a b hab => hmono.injective (by unfold thV at hab; linarith)
  have hPne := lagrangeFactor_eval_ne_zero_of_injective hθinj s

  have hstart : ∃ u : Fin n → D, (∀ c, u c ∈ V) ∧ φ (P u) ≠ 0 := by
    by_contra hne
    push_neg at hne
    have h0 : φ (P x) = 0 := generated_eigenspace_annihilate EN φ hφ P hPcomm hPmem hne (hgen x ((hX0mem x).1 hx).1)
    rw [hPon x hx, map_smul] at h0
    exact hφx ((smul_eq_zero.1 h0).resolve_left hPne)
  obtain ⟨u0, hu0V, hu0φ⟩ := hstart
  obtain ⟨piV, hpiV⟩ : ∃ piV : Submodule ℂ (Fin n → D), piV = Submodule.pi Set.univ (fun _ => V) :=
    ⟨_, rfl⟩
  have hpiV_mem : ∀ u, u ∈ piV ↔ ∀ c, u c ∈ V := fun u => by rw [hpiV]; simp [Submodule.mem_pi]
  have hpiVfd : FiniteDimensional ℂ piV := by rw [hpiV]; exact finiteDimensional_pi_submodule hV.1
  have hpiVst : IsKStableSub ε (tensV E) piV := by
    intro a b hab u hu
    rw [hpiV_mem] at hu ⊢
    intro c
    rw [entry_bounds_of_partialSum]
    refine V.add_mem (hV.2.1 a b hab _ (hu c)) ?_
    split_ifs
    · exact hu b
    · exact V.zero_mem
  have hpiVG : ∀ u ∈ piV, ∀ c, u c ∈ genSub E V := fun u hu c => le_generatedSubmodule ((hpiV_mem u).1 hu c)
  have hS0fd : FiniteDimensional ℂ (piV.map P) := inferInstance
  have hS0X : piV.map P ≤ X0 := by rintro _ ⟨u, hu, rfl⟩; exact hPX u (hpiVG u hu)
  have hS0st : IsKStableSub ε (tensV E) (piV.map P) := by
    rintro a b hab _ ⟨u, hu, rfl⟩
    rw [← hPcomm]
    exact Submodule.mem_map_of_mem (hpiVst a b hab u hu)

  have himg : ∀ S : Submodule ℂ (Fin n → D), S ≤ X0 → IsKStableSub ε (tensV E) S →
      IsKStableSub ε EN (S.map φ) := by
    rintro S hSX hSst a b hab _ ⟨f, hf, rfl⟩
    rw [← hφ a b f ((hX0mem f).1 (hSX hf)).1]
    exact Submodule.mem_map_of_mem (hSst a b hab f hf)
  have hcone : ∀ S : Submodule ℂ (Fin n → D), FiniteDimensional ℂ S → S ≤ X0 →
      IsKStableSub ε (tensV E) S → ∀ (W : Submodule ℂ N) (ν : Fin n → ℝ), W ≤ S.map φ →
      IsKIrrHW ε EN ν W → InRootCone (ν - lowK ε (lam + Pi.single s 1)) := by
    intro S hfd hSX hSst W ν hWS hW
    obtain ⟨w, hwW, hw0, hwK⟩ := hW.2.2.2
    obtain ⟨f0, hf0, hf0eq⟩ := Submodule.mem_map.1 (hWS hwW)
    obtain ⟨f, hfS, hfK, hff⟩ := partialSum_succ_alt hKD φ hfd hSst
      (fun a b _ g hg => hφ a b g ((hX0mem g).1 (hSX hg)).1) hf0 (by rw [hf0eq]; exact hwK)
    refine hK2 ν f (hSX hfS) ?_ hfK
    rintro rfl
    rw [map_zero, hf0eq] at hff
    exact hw0 hff.symm

  have hS0ne : (piV.map P).map φ ≠ ⊥ := by
    intro h0
    have : φ (P u0) ∈ (piV.map P).map φ :=
      Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ((hpiV_mem u0).2 hu0V))
    rw [h0, Submodule.mem_bot] at this
    exact hu0φ this
  obtain ⟨W1, hW1S, ν1, hW1⟩ := exists_kIrreducible_highestWeight hEN hKN inferInstance (himg _ hS0X hS0st) hS0ne
  obtain ⟨w1, hw1W, hw10, hw1K⟩ := hW1.2.2.2
  obtain ⟨v1, hv1, hv1eq⟩ := Submodule.mem_map.1 (hW1S hw1W)
  obtain ⟨u1, hu1, rfl⟩ := Submodule.mem_map.1 hv1
  have hgP : ∀ a b, ε a = ε b → ∀ g ∈ piV, (φ ∘ₗ P) (tensV E a b g) = EN a b ((φ ∘ₗ P) g) := by
    intro a b _ g hg
    show φ (P (tensV E a b g)) = EN a b (φ (P g))
    rw [hPcomm]
    exact hφ a b _ (hPmem g (hpiVG g hg))
  have hyP : IsKHWVec ε EN ν1 ((φ ∘ₗ P) u1) := by
    show IsKHWVec ε EN ν1 (φ (P u1))
    rw [hv1eq]; exact hw1K
  obtain ⟨y, hyV, hyK, hyeq⟩ := partialSum_succ_alt hKD (φ ∘ₗ P) hpiVfd hpiVst hgP hu1 hyP
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h0 : (φ ∘ₗ P) 0 = 0 := map_zero _
    rw [h0] at hyeq
    change 0 = φ (P u1) at hyeq
    rw [hv1eq] at hyeq
    exact hw10 hyeq.symm
  obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hy0
  have hwt : ∀ a, E a a (y c0) = (((ν1 - Pi.single c0 1 : Fin n → ℝ) a : ℝ) : ℂ) • y c0 := by
    intro a
    have h1 := congrFun (hyK.1 a) c0
    rw [entry_bounds_of_partialSum, Pi.smul_apply] at h1
    by_cases hac : c0 = a
    · subst hac
      rw [if_pos rfl] at h1
      rw [Pi.sub_apply, Pi.single_eq_same, Complex.ofReal_sub, Complex.ofReal_one, sub_smul,
        one_smul, ← h1]
      abel
    · rw [if_neg hac, add_zero] at h1
      rw [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hac), sub_zero, h1]
  obtain ⟨u, huV, hu0, huK⟩ := hV.2.2.2
  have hbd1 : ∀ k, kirrPs k ν1 ≤ kirrPs k (lowK ε lam + Pi.single c0 1) := by
    intro k
    have := kirrPs_le hE hV huV hu0 huK (((hpiV_mem y).1 hyV) c0) hc0 hwt k
    rw [partialSum_sub] at this
    rw [rootCone_entry_int]; linarith

  let good : (Fin n → ℝ) → Prop := fun ν =>
    (∃ S : Submodule ℂ (Fin n → D), FiniteDimensional ℂ S ∧ S ≤ X0 ∧ IsKStableSub ε (tensV E) S ∧
      ∃ W ≤ S.map φ, IsKIrrHW ε EN ν W) ∧ ∀ k, kirrPs k ν ≤ kirrPs k (lowK ε lam + Pi.single c0 1)
  have hgoodL : ∀ ν, good ν →
      ∃ M : ℕ, kUnitWtLin ν = kUnitWtLin (lowK ε (lam + Pi.single s 1)) + M := by
    rintro ν ⟨⟨S, hfd, hSX, hSst, W, hWS, hW⟩, -⟩
    obtain ⟨M, hM⟩ := tensorAction_ofLp (hcone S hfd hSX hSst W ν hWS hW)
    exact ⟨M, by rw [unitWeightSum_sub] at hM; linarith⟩
  have hex : ∃ M : ℕ, ∃ ν, good ν ∧ kUnitWtLin ν = kUnitWtLin (lowK ε (lam + Pi.single s 1)) + M := by
    have hg1 : good ν1 := ⟨⟨piV.map P, hS0fd, hS0X, hS0st, W1, hW1S, hW1⟩, hbd1⟩
    obtain ⟨M, hM⟩ := hgoodL ν1 hg1
    exact ⟨M, ν1, hg1, hM⟩
  obtain ⟨ν0, ⟨⟨S1, hS1fd, hS1X, hS1st, W0, hW0S, hW0⟩, hbd0⟩, hL0⟩ := Nat.find_spec hex
  have hmin : ∀ ν, good ν → kUnitWtLin ν0 ≤ kUnitWtLin ν := by
    intro ν hg
    obtain ⟨M, hM⟩ := hgoodL ν hg
    have h1 := Nat.find_min' hex ⟨ν, hg, hM⟩
    have h2 : ((Nat.find hex : ℕ) : ℝ) ≤ M := by exact_mod_cast h1
    rw [hL0, hM]; linarith

  have hcone0 := hcone S1 hS1fd hS1X hS1st W0 ν0 hW0S hW0
  obtain ⟨w0, hw0W, hw00, hw0K⟩ := hW0.2.2.2
  have hdom : ∀ a b : Fin n, a < b → ε a = ε b → ν0 b ≤ ν0 a :=
    fun a b hab hε => highestWeight_dominant hEN hKN hw00 hw0K hab hε
  obtain ⟨hint'', hSA, hGap, hgN, hbig, heq⟩ := shifted_weight_parameter hint hGL hcone0 hbd0 hdom
  have hW0' : IsKIrrHW ε EN (lowK ε (ν0 + rhoC ε - rhoN ε)) W0 := by rw [lowestKType_shift_inv]; exact hW0

  have hsch : ∀ z ∈ Wm ε EN W0, phi EN 1 z = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨z0', hz0W, hz00⟩ := hne
    have : FiniteDimensional ℂ (ncV ε W0 1) := finiteDimensional_ncV hW0.1 1
    have hfdW : FiniteDimensional ℂ (Wm ε EN W0) := Submodule.finiteDimensional_of_le Wm_le_ncV
    have hWst : IsKStableSub ε (bAct EN 1) (Wm ε EN W0) := Wm_kStable hEN hUN hW0'
    have hT'st : IsKStableSub ε EN ((Wm ε EN W0).map (phi EN 1)) := by
      rintro a b hab _ ⟨z, hz, rfl⟩
      rw [← phi_bAct hEN 1 hab z]
      exact Submodule.mem_map_of_mem (hWst a b hab z hz)
    have hT'ne : (Wm ε EN W0).map (phi EN 1) ≠ ⊥ := by
      intro h0
      have : phi EN 1 z0' ∈ (Wm ε EN W0).map (phi EN 1) := Submodule.mem_map_of_mem hz0W
      rw [h0, Submodule.mem_bot] at this
      exact hz00 this
    obtain ⟨W', hW'T, ν', hW'⟩ := exists_kIrreducible_highestWeight hEN hKN inferInstance hT'st hT'ne
    obtain ⟨w', hw'W, hw'0, hw'K⟩ := hW'.2.2.2
    obtain ⟨z0, hz0, hz0eq⟩ := Submodule.mem_map.1 (hW'T hw'W)
    obtain ⟨z1, hz1, -, hkhw1, hfz1⟩ := lift_khw (A := bAct EN 1) (bAct_isKUnitary hUN 1) (phi EN 1)
      (fun a b hab z => phi_bAct hEN 1 hab z) hfdW hWst hz0 (by rw [hz0eq]; exact hw'K)
    have hz10 : z1 ≠ 0 := by
      rintro rfl
      rw [map_zero, hz0eq] at hfz1
      exact hw'0 hfz1.symm
    obtain ⟨a, b, hab, -, hν'⟩ := Wm_khw hEN hUN hW0' hSA hGap hbig hz1 hz10 hkhw1
    rw [lowestKType_shift_inv] at hν'
    let S2 : Submodule ℂ (Fin n → D) := S1 ⊔ ⨆ a : Fin n, ⨆ b : Fin n, S1.map (tensV E a b)
    have hmapmem : ∀ a b z, z ∈ S1 → tensV E a b z ∈ S2 := fun a b z hz =>
      Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
        (Submodule.mem_map_of_mem hz)))
    have hS2fd : FiniteDimensional ℂ S2 := inferInstance
    have hS2X : S2 ≤ X0 := sup_le hS1X (iSup_le fun a => iSup_le fun b => by
      rintro _ ⟨z, hz, rfl⟩
      exact hX0st a b z (hS1X hz))
    have hS2st : IsKStableSub ε (tensV E) S2 := by
      intro c d hcd v hv
      have hle : S2 ≤ S2.comap (tensV E c d) := by
        refine sup_le (fun z hz => Submodule.mem_sup_left (hS1st c d hcd z hz))
          (iSup_le fun a => iSup_le fun b => ?_)
        rintro _ ⟨z, hz, rfl⟩
        show tensV E c d (tensV E a b z) ∈ S2
        have hcm := LinearMap.congr_fun (hT.1 c d a b) z
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at hcm
        rw [sub_eq_iff_eq_add] at hcm
        rw [hcm]
        refine S2.add_mem (S2.sub_mem ?_ ?_) (hmapmem a b _ (hS1st c d hcd z hz))
        · split_ifs
          · exact hmapmem _ _ z hz
          · exact S2.zero_mem
        · split_ifs
          · exact hmapmem _ _ z hz
          · exact S2.zero_mem
      exact hle hv
    have hT'le : (Wm ε EN W0).map (phi EN 1) ≤ S2.map φ := by
      rintro _ ⟨z, hz, rfl⟩
      rw [sch_phi_one_apply]
      refine Submodule.sum_mem _ fun p _ => ?_
      have hzp : z (fun _ => p) ∈ W0 := mem_V_of_mem_ncV (Wm_le_ncV hz) _
      obtain ⟨f, hf, hfeq⟩ := Submodule.mem_map.1 (hW0S hzp)
      rw [← hfeq, ← hφ p.1 p.2 f ((hX0mem f).1 (hS1X hf)).1]
      exact Submodule.mem_map_of_mem (hmapmem _ _ f hf)
    have hgood' : good ν' := ⟨⟨S2, hS2fd, hS2X, hS2st, W', hW'T.trans hT'le, hW'⟩, fun k => by
      rw [hν', partialSum_sub]; linarith [partialSum_root_nonneg hab k, hbd0 k]⟩
    have hlt : kUnitWtLin ν' < kUnitWtLin ν0 := by
      rw [hν', unitWeightSum_sub, unitWeightSum_finset_sum hab]
      have hab' : (a : ℕ) < b := hab
      have : (0 : ℝ) < (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (b : ℕ) - (a : ℕ))
      linarith
    exact absurd (hmin ν' hgood') (not_le.2 hlt)

  have hcX : ∀ f ∈ X0, casimir (tensV E) f = ((casVal (lam + Pi.single s 1) : ℝ) : ℂ) • f := by
    intro f hf
    obtain ⟨hfG, hfe⟩ := (hX0mem f).1 hf
    have h1 : (fun c => casimir E (f c)) = ((casVal lam : ℝ) : ℂ) • f :=
      funext fun c => casimir_genSub hE hc (f c) (hfG c)
    rw [hT.2.2.1 f, hfe, h1, casimirValue_add_single]
    push_cast
    rw [add_smul, add_smul, mul_smul]
  have hcas0 : ∀ v ∈ W0, casimir EN v = ((casVal (lam + Pi.single s 1) : ℝ) : ℂ) • v := by
    intro v hv
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 (hW0S hv)
    rw [casimir_map_intertwiner EN φ hφ ((hX0mem f).1 (hS1X hf)).1, hcX f (hS1X hf), map_smul]

  have hsc := schmid_casimir n ε ν0 (h - 2) _ N EN W0 hEN hUN hW0 hsch hcas0 hint'' hSA hGap hgN hp hq
  have hreal : casVal (lam + Pi.single s 1) = casVal (ν0 + rhoC ε - rhoN ε) := by exact_mod_cast hsc
  have hβ0 := cone_norm n (lam + Pi.single s 1) (ν0 - lowK ε (lam + Pi.single s 1)) hmono'.antitone
    hcone0 (by rw [← heq]; unfold casVal at hreal; linarith)
  have hν0 : ν0 = lowK ε (lam + Pi.single s 1) := sub_eq_zero.1 hβ0
  refine ⟨W0, ?_, by rw [← hν0]; exact hW0, hcas0⟩
  rw [← hX0]
  exact hW0S.trans (Submodule.map_mono hS1X)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
