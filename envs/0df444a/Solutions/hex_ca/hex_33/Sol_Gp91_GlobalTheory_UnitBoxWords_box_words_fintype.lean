-- Prove2me | solution 1 for Gp91.GlobalTheory.UnitBoxWords.box_words_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T04:02:42.601507+00:00
-- url     : https://prove2.me/submissions/3c649d7e-8e41-46b2-a9fc-485af5bb9fa1

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_60.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesProperties
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_9d.hex_dc.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_KFiniteDerivativesFiniteSpan
import Theorems.hex_56.hex_00.Thm_Gp91_GlobalTheory_UnitBoxWords_exists_box_generators
import Theorems.hex_a6.hex_e3.Thm_Gp91_GlobalTheory_UnitBoxWords_dsig_sum_letter
import Theorems.hex_25.hex_38.Thm_Gp91_GlobalTheory_UnitBoxWords_dsig_sum_vec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_3b.Thm_Gp91_GlobalTheory_DerivedAction_dsig_TK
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
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.UnitBoxWords
open PI.UpqRep GlobalTheory.DerivedAction
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ}
namespace Gp91.GlobalTheory.UnitBoxWords
theorem _root_.solution (hK : PI.KFinSmooth) (R : Rep k r) (hR : R.IsDG ε mu) {x : R.H} (hx : x ∈ R.TK) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (xs : ι → R.H), (∀ i, xs i ∈ R.TK) ∧ ∀ a : List (Mx k r),
      (∀ Y ∈ a, B.unitLie k r Y) → a.length ≤ m → ∃ co : ι → ℝ, (∀ i, |co i| ≤ 1) ∧
        dsigW (k := k) (r := r) R.σ a x = ∑ i, (co i : ℂ) • xs i := by
  obtain ⟨J, hJ, Z, hZ, hgen⟩ := Gp91.GlobalTheory.UnitBoxWords.exists_box_generators k r
  have h0 : InLieHpk k r 0 := (lieSubspace k r).zero_mem
  have hW0 : ∀ v : R.H, dsigW (k := k) (r := r) R.σ [] v = v := fun v => rfl
  have hWc : ∀ (X : Mx k r) (a : List (Mx k r)) (v : R.H), dsigW (k := k) (r := r) R.σ (X :: a) v =
      dsig (k := k) (r := r) R.σ X (dsigW (k := k) (r := r) R.σ a v) := fun X a v => rfl
  induction m with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => x, fun _ => hx, ?_⟩
    intro a _ ha
    have hnil : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    rw [hW0]
    simp
  | succ m ih =>
    obtain ⟨ι, hι, xs, hxs, hrep⟩ := ih
    have hxsm : ∀ i, xs i ∈ R.sm := fun i => (Gp91.GlobalTheory.DerivedAction.dsig_TK hK R hR h0 (xs i) (hxs i)).1
    refine ⟨ι ⊕ (J × ι), inferInstance,
      Sum.elim xs (fun p => dsig (k := k) (r := r) R.σ (Z p.1) (xs p.2)), ?_, ?_⟩
    · rintro (i | ⟨j, i⟩)
      · exact hxs i
      · exact (Gp91.GlobalTheory.DerivedAction.dsig_TK hK R hR (hZ j) (xs i) (hxs i)).2
    · intro a ha hlen
      rcases Nat.lt_or_ge a.length (m + 1) with hlt | hge
      · obtain ⟨co, hco, heq⟩ := hrep a ha (by omega)
        refine ⟨Sum.elim co (fun _ => 0), ?_, ?_⟩
        · rintro (i | p)
          · exact hco i
          · simp
        · rw [heq, Fintype.sum_sum_type]
          simp
      · obtain ⟨Y, a', rfl⟩ : ∃ Y a', a = Y :: a' := by
          cases a with
          | nil => simp at hge
          | cons Y a' => exact ⟨Y, a', rfl⟩
        have hY : B.unitLie k r Y := ha Y List.mem_cons_self
        have ha' : ∀ Y' ∈ a', B.unitLie k r Y' := fun Y' h => ha Y' (List.mem_cons_of_mem _ h)
        obtain ⟨co, hco, heq⟩ := hrep a' ha' (by simp at hlen; omega)
        obtain ⟨cg, hcg, hYeq⟩ := hgen Y hY
        refine ⟨Sum.elim (fun _ => 0) (fun p => cg p.1 * co p.2), ?_, ?_⟩
        · rintro (i | ⟨j, i⟩)
          · simp
          · simp only [Sum.elim_inr]
            rw [abs_mul]
            exact mul_le_one₀ (hcg j) (abs_nonneg _) (hco i)
        · have hvTK : dsigW (k := k) (r := r) R.σ a' x ∈ R.TK := by
            rw [heq]
            exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hxs i))
          have hvsm := (Gp91.GlobalTheory.DerivedAction.dsig_TK hK R hR h0 _ hvTK).1
          rw [hWc, hYeq, Gp91.GlobalTheory.UnitBoxWords.dsig_sum_letter hZ cg hvsm, heq]
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
            zero_add]
          apply Finset.sum_congr rfl
          intro j _
          rw [Gp91.GlobalTheory.UnitBoxWords.dsig_sum_vec R (hZ j) Finset.univ (fun i => (co i : ℂ)) hxsm,
            Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul, Complex.ofReal_mul]
end Gp91.GlobalTheory.UnitBoxWords
