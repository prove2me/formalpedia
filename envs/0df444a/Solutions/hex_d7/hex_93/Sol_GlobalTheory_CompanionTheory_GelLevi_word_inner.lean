-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelLevi.word_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:57:30.36234+00:00
-- url     : https://prove2.me/submissions/2007c992-1be9-427d-9093-be7ec593e5ad

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
import Theorems.hex_46.hex_02.Thm_GlobalTheory_CompanionTheory_GelLevi_wordOp_cons
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_CompanionTheory_GelLevi_wordWt_cons
import Theorems.hex_8b.hex_15.Thm_GlobalTheory_CompanionTheory_GelLevi_wordWt_append
import Theorems.hex_f4.hex_5a.Thm_GlobalTheory_CompanionTheory_GelLevi_wordOp_swap
import Theorems.hex_cd.hex_90.Thm_GlobalTheory_CompanionTheory_GelLevi_word_stab
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
variable (T : ι → ι → Module.End R M) (blk : ι → ℕ) (F Z : AddSubgroup M)
namespace GlobalTheory.CompanionTheory.GelLevi
theorem _root_.solution (comm : ∀ a b c d, T a b * T c d - T c d * T a b =
      (if b = c then T a d else 0) - (if d = a then T c b else 0))
    (stab : ∀ a b, ∀ x ∈ F, T a b x ∈ F)
    (pos : ∀ a b, blk a < blk b → ∀ x ∈ F, T a b x ∈ Z) {f : M} (hf : f ∈ F) (k : ℕ)
    (hk : ∀ w : List (ι × ι), w.length < k → 0 ≤ wordWt blk w → wordOp T w f ∈ Z)
    (p : List (ι × ι)) : ∀ (x : ι × ι) (t : List (ι × ι)), (∀ q ∈ p, ¬ blk q.1 < blk q.2) →
      blk x.1 < blk x.2 → (p ++ x :: t).length = k → 0 ≤ wordWt blk (p ++ x :: t) →
      wordOp T (p ++ x :: t) f ∈ Z := by
  induction p using List.reverseRecOn with
  | nil =>
    intro x t _ hx _ _
    simp only [List.nil_append, wordOp_cons, Module.End.mul_apply]
    exact pos _ _ hx _ (word_stab T F stab _ hf)
  | append_singleton q y ih =>
    intro x t hp hx hl hw
    obtain ⟨a, b⟩ := y
    obtain ⟨c, d⟩ := x
    have e0 : (q ++ [(a, b)]) ++ (c, d) :: t = q ++ (a, b) :: (c, d) :: t := by simp
    rw [e0] at hl hw ⊢
    rw [wordOp_swap T comm]
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    have hwt : wordWt blk (q ++ (a, b) :: (c, d) :: t) =
        wordWt blk q + ((blk b : ℤ) - blk a + ((blk d : ℤ) - blk c + wordWt blk t)) := by
      simp only [wordWt_append, wordWt_cons]
    have hlen : (q ++ (a, b) :: (c, d) :: t).length = q.length + t.length + 2 := by
      simp; omega
    refine Z.sub_mem (Z.add_mem (ih (c, d) ((a, b) :: t) ?_ hx ?_ ?_) ?_) ?_
    · exact fun r hr => hp r (by simp [hr])
    · rw [← hl]; simp
    · rw [hwt] at hw
      simp only [wordWt_append, wordWt_cons]
      omega
    · split_ifs with hbc
      · subst hbc
        refine hk _ ?_ ?_
        · rw [← hl, hlen]; simp; omega
        · rw [hwt] at hw
          simp only [wordWt_append, wordWt_cons]
          omega
      · simp
    · split_ifs with had
      · subst had
        refine hk _ ?_ ?_
        · rw [← hl, hlen]; simp; omega
        · rw [hwt] at hw
          simp only [wordWt_append, wordWt_cons]
          omega
      · simp
end GlobalTheory.CompanionTheory.GelLevi
