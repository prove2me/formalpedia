-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupRep.near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:47:32.536571+00:00
-- url     : https://prove2.me/submissions/1e43c1dc-5834-4a95-b0bc-4ede3cfdc1c5

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Theorems.hex_a4.hex_5f.Thm_GlobalTheory_CompanionTheory_CupRep_d_mem
import Theorems.hex_aa.hex_de.Thm_GlobalTheory_CompanionTheory_CupRep_bil
import Theorems.hex_2c.hex_27.Thm_GlobalTheory_CompanionTheory_CupRep_cup_mem
import Theorems.hex_b0.hex_b2.Thm_GlobalTheory_CompanionTheory_CupRep_fc_mem
import Theorems.hex_72.hex_0c.Thm_GlobalTheory_CompanionTheory_CupRep_d_fc_mem
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_CompanionTheory_CupRep_FC_anti
import Theorems.hex_fe.hex_6f.Thm_GlobalTheory_CompanionTheory_CupRep_cup_fc
import Theorems.hex_d1.hex_e8.Thm_GlobalTheory_CompanionTheory_CupRep_bd_cup
import Theorems.hex_61.hex_f2.Thm_GlobalTheory_CompanionTheory_CupRep_b_cup_dh
import Theorems.hex_9b.hex_47.Thm_GlobalTheory_CompanionTheory_CupRep_sum_snoc
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.CupRep
theorem _root_.solution (hF : IsFil Φ Fil) (hc : E.GrConst Fil) : ∀ (m : ℕ) (ℓ : Fin m → CH.Cn (CH.modF Φ.A) 1)
    (c : Fin m → Fin d → Φ.A.obj E.D) (h : Fin m → CH.Cn (CH.modF Φ.A) 0),
    (∀ k, h k ∈ FC (Fil ((1 : ℕ) : ℤ)) 0) →
    (∀ k, ℓ k - (∑ i, fc E σ ![i] (c k i) + CH.d (CH.modF Φ.A) 0 (h k)) ∈ FC (Fil ((1 + 1 : ℕ) : ℤ)) 1) →
    ∃ g, IsBd Fil m g ∧ cupListC Φ.A ℓ - ∑ I : Fin m → Fin d, fc E σ I (∏ k, c k (I k)) - g ∈
      FC (Fil ((m + 1 : ℕ) : ℤ)) m := by
  intro m
  induction m with
  | zero =>
    intro ℓ c h _ _
    refine ⟨0, rfl, ?_⟩
    have e : cupListC Φ.A ℓ - ∑ I : Fin 0 → Fin d, fc E σ I (∏ k, c k (I k)) - 0 = 0 := by
      funext s
      rw [sub_zero, Fintype.sum_unique, Pi.sub_apply]
      change (1 : Φ.A.obj (s.obj (Fin.last 0))) - E.form σ _ _ s = 0
      simp [Frame.form]
      exact sub_eq_zero.2 (map_one (Φ.A.map (σ (s.obj 0))).hom).symm
    rw [e]
    exact zero_mem _
  | succ m ih =>
    intro ℓ c h hh he
    obtain ⟨g, hg, hr⟩ := ih (fun i => ℓ i.castSucc) (fun i => c i.castSucc) (fun i => h i.castSucc)
      (fun k => hh _) (fun k => he _)
    set l := ℓ (Fin.last m) with hl_def
    set b : CH.Cn (CH.modF Φ.A) 1 := ∑ i, fc E σ ![i] (c (Fin.last m) i) with hb_def
    set t := CH.d (CH.modF Φ.A) 0 (h (Fin.last m)) with ht_def
    set B : CH.Cn (CH.modF Φ.A) m := ∑ I : Fin m → Fin d, fc E σ I (∏ k, c k.castSucc (I k)) with hB_def
    set L := cupListC Φ.A fun i => ℓ (Fin.castSucc i) with hL_def
    have hfe : l - (b + t) ∈ FC (Fil ((1 + 1 : ℕ) : ℤ)) 1 := he (Fin.last m)
    have ht : t ∈ FC (Fil ((1 : ℕ) : ℤ)) 1 := d_mem (hh _)
    have hb : b ∈ FC (Fil ((1 : ℕ) : ℤ)) 1 := sum_mem fun i _ => fc_mem E σ hF ![i] _
    have hl : l ∈ FC (Fil ((1 : ℕ) : ℤ)) 1 := by
      have := add_mem (FC_anti hF (r := ((1 : ℕ) : ℤ)) (by simp) hfe) (add_mem hb ht)
      rwa [sub_add_cancel] at this
    have hdb : CH.d (CH.modF Φ.A) 1 b ∈ FC (Fil ((1 + 1 : ℕ) : ℤ)) (1 + 1) := by
      rw [hb_def, map_sum]
      exact sum_mem fun i _ => d_fc_mem E σ hF hc ![i] _
    have hdl : CH.d (CH.modF Φ.A) 1 l ∈ FC (Fil ((1 + 1 : ℕ) : ℤ)) (1 + 1) := by
      have e : l = (l - (b + t)) + (b + t) := by abel
      rw [e, map_add, map_add, ht_def, CH.d_d, add_zero]
      exact add_mem (d_mem hfe) hdb
    have hB : B ∈ FC (Fil (m : ℤ)) m := sum_mem fun I _ => fc_mem E σ hF I _
    have hdB : CH.d (CH.modF Φ.A) m B ∈ FC (Fil ((m + 1 : ℕ) : ℤ)) (m + 1) := by
      rw [hB_def, map_sum]
      exact sum_mem fun I _ => d_fc_mem E σ hF hc I _
    obtain ⟨H₁, hH₁, hc₁⟩ := bd_cup hF m g hg l hl hdl
    obtain ⟨H₂, hH₂, hc₂⟩ := b_cup_dh hF m B hB hdB (h (Fin.last m)) (hh _)
    refine ⟨CH.d (CH.modF Φ.A) m (H₁ + H₂), ⟨H₁ + H₂, add_mem hH₁ hH₂, rfl⟩, ?_⟩
    have hcup : cupListC Φ.A ℓ = (CH.mulP Φ.A).cupC (rfl : m + 1 = m + 1) L l := rfl
    rw [hcup, map_add, bil _ L B g l b t]
    refine add_mem (add_mem (add_mem (add_mem ?_ hc₁) ?_) hc₂) ?_
    · exact cup_mem hF rfl hr hl
    · have e : (CH.mulP Φ.A).cupC (rfl : m + 1 = m + 1) B b -
          ∑ I : Fin (m + 1) → Fin d, fc E σ I (∏ k, c k (I k)) =
          ∑ I : Fin m → Fin d, ∑ i : Fin d, ((CH.mulP Φ.A).cupC (rfl : m + 1 = m + 1)
            (fc E σ I (∏ k, c k.castSucc (I k))) (fc E σ ![i] (c (Fin.last m) i)) -
            fc E σ (Fin.snoc (α := fun _ => Fin d) I i) ((∏ k, c k.castSucc (I k)) * c (Fin.last m) i)) := by
        have e1 : ∑ I : Fin (m + 1) → Fin d, fc E σ I (∏ k, c k (I k)) = ∑ I : Fin m → Fin d, ∑ i : Fin d,
            fc E σ (Fin.snoc (α := fun _ => Fin d) I i) ((∏ k, c k.castSucc (I k)) * c (Fin.last m) i) := by
          rw [sum_snoc]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have e2 : (CH.mulP Φ.A).cupC (rfl : m + 1 = m + 1) B b = ∑ I : Fin m → Fin d, ∑ i : Fin d,
            (CH.mulP Φ.A).cupC (rfl : m + 1 = m + 1) (fc E σ I (∏ k, c k.castSucc (I k)))
              (fc E σ ![i] (c (Fin.last m) i)) := by
          rw [hB_def, LinearMap.map_sum₂]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [hb_def, map_sum]
        rw [e1, e2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_sub_distrib]
      rw [e]
      exact sum_mem fun I _ => sum_mem fun i _ => cup_fc E σ hF hc I i _ _
    · exact cup_mem hF (r := m) (r' := 1 + 1) rfl hB hfe
end GlobalTheory.CompanionTheory.CupRep
