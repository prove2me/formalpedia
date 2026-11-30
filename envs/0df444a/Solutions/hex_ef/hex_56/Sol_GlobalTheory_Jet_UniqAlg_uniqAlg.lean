-- Prove2me | solution 1 for GlobalTheory.Jet.UniqAlg.uniqAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:19:36.828145+00:00
-- url     : https://prove2.me/submissions/a1cf381c-c3b0-4d37-9eb0-63793d19e50b

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlicesStatement
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraic
import Theorems.hex_6c.hex_cc.Thm_GlobalTheory_Jet_UniqAlg_jmW_zero
import Theorems.hex_42.hex_be.Thm_GlobalTheory_Jet_UniqAlg_jm_thetaA_apply
import Theorems.hex_83.hex_64.Thm_GlobalTheory_Jet_UniqAlg_jm_theta_equiv
import Theorems.hex_6d.hex_15.Thm_GlobalTheory_Jet_UniqAlg_mapArr_apply
import Theorems.hex_83.hex_01.Thm_GlobalTheory_Jet_UniqAlg_kSpan_map
import Theorems.hex_18.hex_70.Thm_GlobalTheory_Jet_UniqAlg_val_mem
import Theorems.hex_dc.hex_4b.Thm_GlobalTheory_Jet_UniqAlg_mapArr_mem
import Theorems.hex_7f.hex_5c.Thm_GlobalTheory_Jet_UniqAlg_mapArr_arrE
import Theorems.hex_27.hex_fe.Thm_GlobalTheory_Jet_UniqAlg_mapArr_perm
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_Jet_UniqAlg_theta_slices
import Theorems.hex_62.hex_48.Thm_GlobalTheory_Jet_UniqAlg_ew_mem_pfil
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_74.Thm_Formalism_REAL_thetaFil
import Theorems.hex_cc.hex_87.Thm_GlobalTheory_T_symmetric_kMap_eq_zero_of_vminus_slices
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet.UniqAlg
section Arrays
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
end Arrays
section Transfer
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {n : ℕ}
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ V')
  (ι : V →ₗ[ℂ] V') (u : V)
private lemma mem_arrV0_iff_forall_mem_kSpan {W : Type} [AddCommGroup W] [Module ℂ W] {j : ℕ} (e : Fin n → Bool)
    (D : Fin n → Fin n → Module.End ℂ W) (w : W) (F : Arr W n j) :
    F ∈ arrV0 e D w j ↔ ∀ α, F α ∈ (if ∀ i, e (α i).1 ≠ e (α i).2 then kSpan e D w else ⊥) := by
  simp only [arrV0, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl
end Transfer
end GlobalTheory.Jet.UniqAlg
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.UniqAlg
namespace GlobalTheory.Jet.UniqAlg
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ) (g : ℝ) (u : V), GlRel E → IsUnitary ε E → KHighest ε E (LamOf ε lam) u → FiniteDimensional ℂ (kSpan ε E u) → (∀ a b : Fin n, a < b → ε a ≠ ε b → g ≤ lam a - lam b) → 2 * (n : ℝ) < g → ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] (E' : Fin n → Fin n → Module.End ℂ V') (ι : V →ₗ[ℂ] V') (ev : V' →ₗ[ℂ] V), GlRel E' → (∀ c d, ε c = ε d → ∀ x ∈ kSpan ε E u, ι (E c d x) = E' c d (ι x)) → (∀ y, ev y ∈ kSpan ε E u) → (∀ c d, ε c = ε d → ∀ y, ev (E' c d y) = E c d (ev y)) → (∀ G ∈ Vminus ε E (LamOf ε lam) u, ∑ a, ∑ b, E' a b (ι (at1 G a b)) = 0) → (∀ x ∈ kSpan ε E u, ev (ι x) = 0) → ∀ (w : List (Fin n × Fin n)), ∀ x ∈ kSpan ε E u, ev (ew E' w (ι x)) = 0 := by
  intro V _ _ n ε E lam g u hE hU hK hfd hgap hg V' _ _ E' ι ev hE' hι hev hevE hVm hevι
  have hPf : ∀ k : ℕ, (∀ m ≤ k, ∀ F ∈ arrV0 ε E u m, ev (thetaA E' m (mapArr ι n m F)) = 0) →
      ∀ y ∈ pfil ε E' (ι u) k, ev y = 0 := by
    intro k hD
    intro y hy
    have hle : pfil ε E' (ι u) k ≤ LinearMap.ker ev := by
      unfold pfil
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, hnc, y, hy, rfl⟩
      rw [kSpan_map ε E E' ι u hι, Submodule.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      let α0 : Fin w.reverse.length → Fin n × Fin n := w.reverse.get
      have hw0 : ew E' w = jmW E' α0 := by
        show ew E' w = ew E' (List.ofFn w.reverse.get).reverse
        rw [List.ofFn_get, List.reverse_reverse]
      have hc0 : ∀ i, ε (α0 i).1 ≠ ε (α0 i).2 := fun i =>
        hnc _ (List.mem_reverse.mp (List.get_mem _ _))
      let F : Arr V n w.reverse.length := WithLp.toLp 2 (fun α => if α = α0 then z else 0)
      have hF : F ∈ arrV0 ε E u w.reverse.length := by
        rw [mem_arrV0_iff_forall_mem_kSpan]
        intro α
        by_cases h : α = α0
        · rw [h, if_pos hc0]
          simpa [F] using hz
        · simp [F, h]
      have hθ : thetaA E' _ (mapArr ι n _ F) = jmW E' α0 (ι z) := by
        rw [jm_thetaA_apply, Finset.sum_eq_single α0]
        · simp [mapArr_apply, F]
        · intro b _ hb
          simp [mapArr_apply, F, hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have h0 := hD _ (by simpa using hw) F hF
      rw [hθ, ← hw0] at h0
      exact h0
    exact hle hy
  have hD : ∀ m, ∀ F ∈ arrV0 ε E u m, ev (thetaA E' m (mapArr ι n m F)) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero =>
        intro F hF
        rw [jm_thetaA_apply, Fintype.sum_unique, jmW_zero, Module.End.one_apply, mapArr_apply]
        exact hevι _ (val_mem ε E u F hF _)
      | succ j =>
        intro F hF
        have hC : ∀ y ∈ pfil ε E' (ι u) j, ev y = 0 :=
          hPf j (fun m hm => ih m (Nat.lt_succ_of_le hm))
        refine GlobalTheory.T.symmetric_kMap_eq_zero_of_vminus_slices V n ε E lam g u j hE hU hK hfd hgap hg
          (ev ∘ₗ thetaA E' (j + 1) ∘ₗ mapArr ι n (j + 1)) ?_ ?_ ?_ ?_ F hF
        · intro G _
          exact hev _
        · intro c d hcd G hG
          simp only [LinearMap.comp_apply]
          rw [mapArr_arrE ε E E' ι u hι G hG c d hcd, jm_theta_equiv E' hE', hevE c d hcd]
        · intro G hG s
          simp only [LinearMap.comp_apply]
          rw [mapArr_perm ι G s, ← sub_eq_zero, ← map_sub]
          exact hC _ ((thetaFil V' n ε E' (ι u) hE').2.2 j _ (mapArr_mem ε E E' ι u hι G hG) s)
        · intro G _ hsl
          simp only [LinearMap.comp_apply]
          rw [theta_slices E' ι G]
          simp [hVm _ (hsl _)]
  intro w x hx
  have hx' : ι x ∈ kSpan ε E' (ι u) := by
    rw [kSpan_map ε E E' ι u hι]
    exact Submodule.mem_map_of_mem hx
  exact hPf w.length (fun m _ => hD m) _
    (ew_mem_pfil ε E' (ι u) hE' (ι x) hx' w)
end GlobalTheory.Jet.UniqAlg
