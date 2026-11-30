-- Prove2me | solution 1 for GlobalTheory.SelfConjMem.sub_blocks_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:22.802224+00:00
-- url     : https://prove2.me/submissions/8f4ddc66-f544-4466-bd0c-8d3b9d89998b

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_21.hex_3d.Thm_GlobalTheory_SelfConjMem_le_rows_of_wt
import Theorems.hex_f5.hex_af.Thm_GlobalTheory_SelfConjMem_poly_eq_prod
import Theorems.hex_cd.hex_d7.Thm_GlobalTheory_SelfConjMem_rkF_eq
import Theorems.hex_8f.hex_71.Thm_GlobalTheory_SelfConjMem_one_type
import Theorems.hex_4c.hex_65.Thm_GlobalTheory_SelfConjMem_cf_ne
import Theorems.hex_c2.hex_73.Thm_GlobalTheory_SelfConjMem_sub_minor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e4.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_RF_sum_get
import Theorems.hex_89.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RawChart_sum_mem
import Theorems.hex_02.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_RawChart_zero_mem
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SelfConjMem
variable {C : Type} [Field C] {V : VF C} {Ty : Type} [Fintype Ty] {r : Ty → ℕ} {Orb : Type} [Fintype Orb]
  (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) (gm : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C)
  {J : Orb → Fin 2 → Type} [∀ o g, Fintype (J o g)]
  (X : ∀ o, RowData C V 2 (fun _ => Σ s : ZMod 2, Fin (r (tau o s))) (J o)) (F : ∀ o, RF.Flag (X o))
namespace GlobalTheory.SelfConjMem
theorem _root_.solution (hbij : Function.Bijective fun x : Orb × ZMod 2 => tau x.1 x.2)
    (O : Subring C) (hO : ∀ o s i j, gm o s i j ∈ O) (cc : Ty → Ty) (hcc : ∀ τ, cc τ ≠ τ) (isX : Ty → Prop)
    (a : Ty → ℕ → ℕ) (hdom : ∀ τ i j, i ≤ j → j < r τ → a τ j ≤ a τ i)
    (hty : ∀ o g c, ((X o).G g).ty (Sum.inl c) = c.1 + sh g)
    (hen : ∀ o g a q, (((F o).en g a q).2 : ℕ) = q) (hn : ∀ o, r (tau o 1) < (X o).n)
    (L : Orb → List (RF.GlobalTheory 2 × ℝ))
    (hmon : ∀ o, ∀ q ∈ L o, ∀ g e N, q.1 = RF.GlobalTheory.mon g e N → ∃ s : ZMod 2, ∀ a k, a ≠ s → e a k = 0)
    (hwt : ∀ o s k, ((L o).map fun q => q.1.wt (X o) 0 s k + q.1.wt (X o) 1 (s + 1) k).sum =
      gap (r (tau o s)) (a (tau o s)) k)
    (pc : (Σ o, Σ i : Fin (L o).length, Fin (RF.rowsAt X L o i)) → Fin N) (hpc : Function.Injective pc) :
    MvPolynomial.aeval (sub tau pl gm)
      (∏ o, toAll (I := fun (o : Orb) (_ : Fin 2) => Σ s : ZMod 2, Fin (r (tau o s))) o
        (prodAll (RF.plAt N pc o) fun i => (RF.blkAt L o i).poly (X o) (F o))) ∈ HaO r n C O cc isX a := by
  have hwt' : ∀ o s k, ∑ i : Fin (L o).length, ∑ g, (RF.blkAt L o i).wt (X o) g (s + sh g) k =
      gap (r (tau o s)) (a (tau o s)) k := by
    intro o s k
    rw [← hwt, ← RF.sum_get]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : s + sh 0 = s := add_zero s
    have e1 : s + sh 1 = s + 1 := rfl
    rw [e0, e1]
  have hsupp : ∀ o i g b k, (RF.blkAt L o i).wt (X o) g b k ≠ 0 → 1 ≤ k ∧ k ≤ (X o).rkF g b := by
    intro o i g b k h
    obtain ⟨s, rfl⟩ : ∃ s, b = s + sh g := ⟨b - sh g, by ring⟩
    rw [rkF_eq (X o) (hty o)]
    refine (gap_sums _ _ (hdom (tau o s))).1 k ?_
    rw [← hwt']
    intro e
    exact h (Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 e i (Finset.mem_univ _)) g (Finset.mem_univ _))
  have key := GlobalTheory.CombMinor.prod_det_mem_HaO Ty r n C O cc isX a
    (Σ o, Fin (L o).length × Fin 2 × Σ s : ZMod 2, Fin (r (tau o s)))
    (fun α => tau α.1 α.2.2.2.1) (fun α => α.2.2.2.2 + 1) (fun α => α.2.2.2.2.2)
    (fun α ρ b => cf pl (fun ρ => pc ⟨α.1, α.2.1, ρ⟩) (fun col => gm α.1 α.2.2.2.1 col α.2.2.1) ρ b)
    (fun α => (RF.blkAt L α.1 α.2.1).wt (X α.1) α.2.2.1 (α.2.2.2.1 + sh α.2.2.1) (α.2.2.2.2 + 1)) ?_ hcc ?_ ?_
  · convert key using 1
    rw [map_prod, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [Fintype.prod_prod_type]
    have hm : ∀ (K : Type) [Fintype K] (f : K → MvPolynomial (Fin N × WV fun _ => Σ s : ZMod 2, Fin (r (tau o s))) C),
        toAll (I := fun (o : Orb) (_ : Fin 2) => Σ s : ZMod 2, Fin (r (tau o s))) o (∏ i, f i) =
          ∏ i, toAll (I := fun (o : Orb) (_ : Fin 2) => Σ s : ZMod 2, Fin (r (tau o s))) o (f i) :=
      fun K _ f => map_prod _ _ _
    unfold prodAll
    rw [hm, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    beta_reduce
    rw [poly_eq_prod (X o) (F o) _ (hsupp o i), map_prod, hm, map_prod, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [← Equiv.prod_comp (Equiv.addRight (sh g)), map_prod, hm, map_prod, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [Equiv.coe_addRight]
    rw [show Finset.range ((X o).rkF g (s + sh g)) = Finset.range (r (tau o s)) from by rw [rkF_eq (X o) (hty o)],
      Finset.prod_range, map_prod, hm, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases he : (RF.blkAt L o i).wt (X o) g (s + sh g) (k + 1) = 0
    · rw [he, pow_zero, pow_zero, map_one]
      unfold toAll
      rw [map_one, map_one]
    · rw [← sub_minor tau pl gm X F hty hen o (fun ρ => pc ⟨o, i, ρ⟩) g s (k + 1) k.2 (le_rows_of_wt _ _ _ _ _ he)]
      unfold toAll
      rw [map_pow, map_pow, map_pow]
      rfl
  · intro α ρ b
    unfold cf
    split_ifs
    · refine O.sum_mem fun col _ => ?_
      split_ifs
      · exact hO _ _ _ _
      · exact O.zero_mem
    · exact O.zero_mem
  · rintro ⟨o, i, g, s, k⟩ ⟨o', i', g', s', k'⟩ h1 h2 h3 ρ ρ' b
    by_contra hc
    rw [not_or] at hc
    obtain ⟨ρ1, col, e1⟩ := cf_ne _ _ _ _ _ hc.1
    obtain ⟨ρ2, col', e2⟩ := cf_ne _ _ _ _ _ hc.2
    have e3 := hpc (congrArg Prod.fst (pl.injective (e1.symm.trans e2)))
    dsimp only at e3 h1 h2 h3
    obtain rfl : o = o' := congrArg Sigma.fst e3
    obtain rfl : i = i' := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj e3).2)
    obtain rfl : s = s' := one_type (X o) (hty o) (hn o) _ (hmon o _ (List.get_mem _ _)) (hsupp o i) h1 h2
    exact hcc _ h3.symm
  · intro τ i
    obtain ⟨⟨o, s⟩, rfl⟩ := hbij.2 τ
    dsimp only at i ⊢
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single o]
    · rw [← ((gap_sums _ _ (hdom (tau o s))).2 _ le_rfl).1 i i.2]
      simp only [Fintype.sum_prod_type, Fintype.sum_sigma, ← hwt']
      rw [Finset.sum_comm (s := Finset.Icc _ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm (s := Finset.Icc _ _)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single s]
      · rw [Fin.sum_univ_eq_sum_range (fun k => if tau o s = tau o s ∧ (i : ℕ) < k + 1 then
          (RF.blkAt L o j).wt (X o) g (s + sh g) (k + 1) else 0), Finset.range_eq_Ico,
          Finset.sum_Ico_add' (fun k => if tau o s = tau o s ∧ (i : ℕ) < k then
            (RF.blkAt L o j).wt (X o) g (s + sh g) k else 0) 0 _ 1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, true_and]
        omega
      · intro s' _ hs
        exact Finset.sum_eq_zero fun k _ => if_neg fun e =>
          hs (congrArg Prod.snd (hbij.1 (a₁ := (o, s')) (a₂ := (o, s)) e.1))
      · simp
    · intro o' _ ho
      exact Finset.sum_eq_zero fun k _ => if_neg fun e =>
        ho (congrArg Prod.fst (hbij.1 (a₁ := (o', k.2.2.1)) (a₂ := (o, s)) e.1))
    · simp
end GlobalTheory.SelfConjMem
