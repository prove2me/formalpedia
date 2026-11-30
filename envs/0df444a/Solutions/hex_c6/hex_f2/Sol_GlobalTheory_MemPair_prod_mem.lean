-- Prove2me | solution 1 for GlobalTheory.MemPair.prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:22.060895+00:00
-- url     : https://prove2.me/submissions/29bf312c-60bc-4a1f-8eea-09274c04289b

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_a6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlagOfLetterNumberingRowData
import Definitions.hex_f5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemChartFamilyAtPlacePairs
import Theorems.hex_ef.hex_25.Thm_GlobalTheory_MemPair_poly_eq
import Theorems.hex_8b.hex_29.Thm_GlobalTheory_MemPair_le_rows
import Theorems.hex_db.hex_75.Thm_GlobalTheory_MemPair_both_groups
import Theorems.hex_3d.hex_13.Thm_GlobalTheory_MemPair_rename_minor
import Theorems.hex_c2.hex_5f.Thm_GlobalTheory_MemPair_sum_fin_gap
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e4.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_RF_sum_get
import Theorems.hex_02.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_RawChart_zero_mem
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_49.hex_ec.Thm_GlobalTheory_CombMinor_prod_det_mem_HaO
import Theorems.hex_97.hex_af.Thm_GlobalTheory_RowAt_gap_sums
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open GlobalTheory GlobalTheory.MemPair
open scoped BigOperators
open Classical Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj GlobalTheory.RowAt
variable {Ty : Type} (r : Ty → ℕ) {Orb : Type} {d : ℕ} (tau : Orb → Fin 2 → ZMod d → Ty)
variable {C : Type} [Field C] {V : VF C} [NeZero d] [Fintype Orb]
namespace GlobalTheory.MemPair
theorem _root_.solution [Fintype Ty] (O : Subring C) (cc : Ty → Ty) (isX : Ty → Prop) (a : Ty → ℕ → ℕ)
    (inj : Function.Injective fun x : Orb × Fin 2 × ZMod d => tau x.1 x.2.1 x.2.2)
    (surj : Function.Surjective fun x : Orb × Fin 2 × ZMod d => tau x.1 x.2.1 x.2.2)
    (hcc : ∀ o g s, cc (tau o g s) = tau o (1 - g) s)
    {J : Orb → Fin 2 → Type} [∀ o g, Fintype (J o g)] (X : ∀ o, RowData C V d (Ix r tau o) (J o))
    (F : ∀ o, RF.Flag (X o)) (h1 : ∀ o g a c, ((F o).en g a c).1 = a)
    (h2 : ∀ o g a c, (((F o).en g a c).2 : ℕ) = c) (hrk : ∀ o g s, (X o).rkF g s = r (tau o g s))
    (hsm : ∀ o g s, r (tau o g s) < (X o).n ∨ r (tau o (1 - g) s) < (X o).n)
    (hdom : ∀ τ i j, i ≤ j → j < r τ → a τ j ≤ a τ i) {n : ℕ} (L : Orb → List (RF.GlobalTheory d × ℝ))
    (hL : ∀ o g s k, ((L o).map fun q => q.1.wt (X o) g s k).sum = gap (r (tau o g s)) (a (tau o g s)) k)
    (pl : (Σ o, Σ i : Fin (L o).length, Fin (RF.rowsAt X L o i)) → Fin n) (hpl : Function.Injective pl) :
    MvPolynomial.rename (toLet r tau)
      (∏ o, toAll o (prodAll (RF.plAt n pl o) fun i => (RF.blkAt L o i).poly (X o) (F o))) ∈
        HaO r n C O cc isX a := by
  have hg1 : ∀ g : Fin 2, 1 - g ≠ g := by decide
  have hL' : ∀ o g s k, ∑ i : Fin (L o).length, (RF.blkAt L o i).wt (X o) g s k =
      gap (r (tau o g s)) (a (tau o g s)) k := by
    intro o g s k
    rw [← hL]
    exact RF.sum_get (L o) fun q => q.1.wt (X o) g s k
  have hle : ∀ o i g s k, (RF.blkAt L o i).wt (X o) g s k ≠ 0 → k ≤ r (tau o g s) := by
    intro o i g s k h
    refine ((gap_sums _ _ (hdom (tau o g s))).1 k ?_).2
    rw [← hL']
    intro h0
    exact h ((Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _))
  have key := GlobalTheory.CombMinor.prod_det_mem_HaO Ty r n C O cc isX a
    (Σ o, Σ _i : Fin (L o).length, Σ g : Fin 2, Σ s : ZMod d, Fin (r (tau o g s) + 1))
    (fun α => tau α.1 α.2.2.1 α.2.2.2.1) (fun α => α.2.2.2.2.val) (fun α => Nat.le_of_lt_succ α.2.2.2.2.2)
    (fun α => ind C (fun ρ => pl ⟨α.1, α.2.1, ρ⟩) α.2.2.2.2.val)
    (fun α => (RF.blkAt L α.1 α.2.1).wt (X α.1) α.2.2.1 α.2.2.2.1 α.2.2.2.2.val) ?_ ?_ ?_ ?_
  · convert key using 1
    rw [map_prod, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun o _ => ?_
    have ht : ∀ (P : Fin (L o).length → MvPolynomial (Fin n × WV (Ix r tau o)) C),
        toAll o (∏ i, P i) = ∏ i, toAll (I := Ix r tau) o (P i) := fun P => by unfold toAll; rw [map_prod]
    rw [prodAll, ht, map_prod, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [poly_eq (X o) (F o) _ (fun g s => r (tau o g s)) (hle o i), toAll, Fintype.prod_sigma]
    simp only [map_prod, map_pow]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases he : (RF.blkAt L o i).wt (X o) g s k.val = 0
    · simp only [he, pow_zero]
    · congr 1
      exact rename_minor r tau o (X o) (F o) (h1 o) (h2 o) (fun ρ => pl ⟨o, i, ρ⟩) g s k.val
        (Nat.le_of_lt_succ k.2) (le_rows _ _ _ _ _ he) (by rw [hrk]; exact Nat.le_of_lt_succ k.2)
  · intro α ρ b
    unfold ind
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem
    · exact O.zero_mem
  · intro τ h
    obtain ⟨⟨o, g, s⟩, rfl⟩ := surj τ
    have h3 : ((o, 1 - g, s) : Orb × Fin 2 × ZMod d) = (o, g, s) := inj ((hcc o g s).symm.trans h)
    simp only [Prod.mk.injEq] at h3
    exact hg1 g h3.2.1
  · rintro ⟨o, i, g, s, k⟩ ⟨o', i', g', s', k'⟩ he he' hσ ρ ρ' b
    have h3 : ((o', g', s') : Orb × Fin 2 × ZMod d) = (o, 1 - g, s) := inj (hσ.trans (hcc o g s))
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hc, hc'⟩ := hc
    simp only [ind] at hc hc'
    split_ifs at hc hc' with a1 a2 a3 a4 <;> try contradiction
    have h4 := hpl (a2.symm.trans a4)
    have h5 : i = i' := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj h4).2)
    subst h5
    obtain ⟨e1, e2⟩ := both_groups _ _ _ _ _ _ _ he he'
    have b1 := k.2
    have b2 := k'.2
    rcases hsm o' g s' with h | h <;> simp only at e1 e2 <;> omega
  · intro τ i
    obtain ⟨⟨o, g, s⟩, rfl⟩ := surj τ
    simp only at i ⊢
    rw [← (((gap_sums _ _ (hdom (tau o g s))).2 _ le_rfl).1 i.val i.2), ← sum_fin_gap, Finset.sum_filter,
      Fintype.sum_sigma, Finset.sum_eq_single o]
    · rw [Fintype.sum_sigma]
      simp only [← hL']
      have : ∀ k : Fin (r (tau o g s) + 1), (if i.val < k.val then
          ∑ j : Fin (L o).length, (RF.blkAt L o j).wt (X o) g s k.val else 0) =
          ∑ j : Fin (L o).length, if i.val < k.val then (RF.blkAt L o j).wt (X o) g s k.val else 0 := by
        intro k
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun k _ => this k]
      refine Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single g]
      · rw [Fintype.sum_sigma, Finset.sum_eq_single s]
        · simp
        · intro s' _ hs
          refine Finset.sum_eq_zero fun k _ => if_neg fun h => hs ?_
          have h3 : ((o, g, s') : Orb × Fin 2 × ZMod d) = (o, g, s) := inj h.1
          simpa using h3
        · simp
      · intro g' _ hs
        refine Finset.sum_eq_zero fun k _ => if_neg fun h => hs ?_
        have h3 : ((o, g', k.1) : Orb × Fin 2 × ZMod d) = (o, g, s) := inj h.1
        simp only [Prod.mk.injEq] at h3
        exact h3.2.1
      · simp
    · intro o' _ hs
      refine Finset.sum_eq_zero fun k _ => if_neg fun h => hs ?_
      have h3 : ((o', k.2.1, k.2.2.1) : Orb × Fin 2 × ZMod d) = (o, g, s) := inj h.1
      simp only [Prod.mk.injEq] at h3
      exact h3.1
    · simp
end GlobalTheory.MemPair
