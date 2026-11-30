-- Prove2me | solution 1 for GlobalTheory.MonBlock.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:05.311393+00:00
-- url     : https://prove2.me/submissions/8f51ffa7-7c79-45d4-80b7-2b7932245dec

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_08.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdFactorialDiag
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypings
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_MonBlock_tan_std
import Theorems.hex_93.hex_5b.Thm_GlobalTheory_MonBlock_isMon_one
import Theorems.hex_74.hex_d4.Thm_GlobalTheory_MonBlock_isMon_pow
import Theorems.hex_e5.hex_b0.Thm_GlobalTheory_MonBlock_isMon_prod
import Theorems.hex_68.hex_4f.Thm_GlobalTheory_MonBlock_IsMon_mem
import Theorems.hex_ca.hex_df.Thm_GlobalTheory_MonBlock_degree_dg
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a5.hex_25.Thm_Formalism_L2_FormalSeriesBounds_tExistsUnique
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_21.hex_fb.Thm_GlobalTheory_CharBlock_mvExp_zero
import Theorems.hex_a0.hex_7a.Thm_GlobalTheory_LegendreBounds_padicValNat_prod_factorial
import Theorems.hex_89.hex_3b.Thm_GlobalTheory_LegendreBounds_upper
import Theorems.hex_79.hex_4c.Thm_GlobalTheory_LegendreFacts_mfact_eq_prod
import Theorems.hex_b9.hex_de.Thm_GlobalTheory_MinorGerm_dg_apply
import Theorems.hex_73.hex_18.Thm_GlobalTheory_MinorGerm_dg_apply_of_notMem
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_MinorGerm_jet_eq
import Theorems.hex_78.hex_d9.Thm_GlobalTheory_MinorGerm_lead_monP
import Theorems.hex_19.hex_2f.Thm_GlobalTheory_MinorGerm_lead_prod
import Theorems.hex_26.hex_03.Thm_GlobalTheory_MinorGerm_low_monG
import Theorems.hex_2c.hex_e4.Thm_GlobalTheory_MinorGerm_low_prod
import Theorems.hex_96.hex_58.Thm_GlobalTheory_MinorGerm_val_coprime
import Theorems.hex_cd.hex_0f.Thm_GlobalTheory_MinorGerm_val_nat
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
noncomputable section
open scoped BigOperators
open Classical
open GlobalTheory GlobalTheory.MonBlock
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries GlobalTheory.MinorGerm
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ}
variable {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
variable [NeZero d]
namespace GlobalTheory.MonBlock
theorem _root_.solution (X : RowData C V d I J) (g : Fin 2) (r : ZMod d → ℕ) (en : ∀ a, Fin (r a) → I g)
    (hinj : ∀ a, Function.Injective (en a)) (hty : ∀ a c, (X.G g).ty (Sum.inl (en a c)) = a)
    (e : ZMod d → ℕ → ℕ) (N : ℕ) :
    ∃ (S : ∀ g, Sys (X.G g)) (t : ∀ g, I g → MvPowerSeries (I g) C), (∀ g, (S g).IsT (t g)) ∧
      ∃ gr : Fin N → MvPowerSeries (WV I) C, (∀ ρ, gr ρ ∈ IntGerm V t) ∧
        V.v (ValOf X.hL (∏ a : ZMod d, MvPolynomial.rename
          (fun x : Fin N × Fin (r a) => ((x.1, ⟨g, en a x.2⟩) : Fin N × WV I))
          (monP C N (r a) (e a))) (fun _ => none) gr) ≤
          (((((∑ a, monDeg N (r a) (e a) : ℕ) : ℝ) / ((V.l : ℝ) - 1)) : ℝ) : WithTop ℝ) ∧
        ((∀ a ρ, monAl N (r a) (e a) ρ < V.l) → V.v (ValOf X.hL (∏ a : ZMod d, MvPolynomial.rename
          (fun x : Fin N × Fin (r a) => ((x.1, ⟨g, en a x.2⟩) : Fin N × WV I))
          (monP C N (r a) (e a))) (fun _ => none) gr) ≤ ((0 : ℝ) : WithTop ℝ)) := by
  choose t ht _ using fun g => tExistsUnique (X.G g) (GlobalTheory.CharBlock.stdSys (X.G g))
  have h0 : ∀ g c, constantCoeff (t g c) = 0 := fun g => (ht g).1
  let j : ∀ a, Fin N × Fin (r a) → Fin N × WV I := fun a x => (x.1, ⟨g, en a x.2⟩)
  have hj : ∀ a a' y y', j a y = j a' y' → a = a' := by
    intro a a' y y' h
    have h1 : en a y.2 = en a' y'.2 := eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2
    rw [← hty a y.2, h1, hty]
  have hj' : ∀ a, Function.Injective (j a) := by
    intro a y y' h
    exact Prod.ext (Prod.mk.inj h).1 (hinj a (eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2))
  let T : Fin N × WV I → MvPowerSeries (Fin N × WV I) C :=
    fun x => rowCopy x.1 (upG x.2.1 (t x.2.1 x.2.2))
  have hT : TangentId T := fun x =>
    ((tan_std _ (ht x.2.1) x.2.2).subst (fun c : I x.2.1 => (⟨x.2.1, c⟩ : WV I))).subst
      fun w : WV I => (x.1, w)
  let gr : Fin N → MvPowerSeries (WV I) C := fun ρ => ∏ a : ZMod d,
    if h : ρ.val < r a then upG g (t g (en a ⟨ρ.val, h⟩)) ^ monAl N (r a) (e a) ρ.val else 1
  have hgr : ∀ ρ, gr ρ ∈ IntGerm V t := fun ρ => IsMon.mem <| isMon_prod h0 _ _ fun a => by
    split_ifs
    · exact isMon_pow h0 _ _ _
    · exact isMon_one h0
  have hlead := lead_prod (C := C)
    (p := fun x : Fin N × WV I => ∃ a y, x = j a y ∧ y.1.val = y.2.val) Finset.univ _ _
    fun a _ => lead_monP (j a) (fun b c => ⟨fun ⟨a', y, h1, h2⟩ => by
      obtain rfl := hj _ _ _ _ h1
      obtain rfl := hj' _ h1
      exact h2, fun h => ⟨a, (b, c), rfl, h⟩⟩) (e a)
  have hlow := low_prod Finset.univ _ _ fun a _ => low_monG (j a) hT (e a)
  have hval : ValOf X.hL (∏ a : ZMod d, MvPolynomial.rename (j a) (monP C N (r a) (e a)))
      (fun _ => none) gr = (mfact (∑ a, dg (j a) (monAl N (r a) (e a))) : C) := by
    rw [← jet_eq hlead hlow]
    unfold ValOf
    congr 1
    have hs : ∀ ρ : Fin N, HasSubst
        (fun w : WV I => (MvPowerSeries.X (ρ, w) : MvPowerSeries (Fin N × WV I) C)) :=
      fun ρ => hasSubst_of_constantCoeff_zero (by simp)
    unfold monG
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun ρ _ => ?_
    have hc : ∀ F, rowCopy ρ F = substAlgHom (hs ρ) F := fun F => by
      rw [coe_substAlgHom]; rfl
    rw [hc, hc, map_zero, GlobalTheory.CharBlock.mvExp_zero, mul_one, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs
    · rw [map_pow, ← hc]
    · rw [map_one]
  refine ⟨fun g => GlobalTheory.CharBlock.stdSys (X.G g), t, ht, gr, hgr, ?_, fun h => ?_⟩
  · rw [hval, GlobalTheory.LegendreFacts.mfact_eq_prod,
      val_nat V.v V.l_prime V.v_l (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _),
      WithTop.coe_le_coe, GlobalTheory.LegendreBounds.padicValNat_prod_factorial V.l V.l_prime]
    have hd : ∑ a, monDeg N (r a) (e a) = ∑ x, (∑ a, dg (j a) (monAl N (r a) (e a))) x := by
      rw [← Finsupp.degree_eq_sum, map_sum]
      exact Finset.sum_congr rfl fun a _ => (degree_dg _ _).symm
    rw [hd, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun ρ _ => GlobalTheory.LegendreBounds.upper V.l V.l_prime _
  · rw [hval, GlobalTheory.LegendreFacts.mfact_eq_prod]
    refine le_of_eq (val_coprime V.v V.l_prime V.v_l fun hd => ?_)
    obtain ⟨x, -, hx⟩ := (Prime.dvd_finset_prod_iff V.l_prime.prime _).1 hd
    refine absurd ((V.l_prime.dvd_factorial).1 hx) (not_le.2 ?_)
    rw [Finsupp.finset_sum_apply]
    by_cases hx' : ∃ a y, x = j a y
    · obtain ⟨a, y, rfl⟩ := hx'
      rw [Finset.sum_eq_single a, dg_apply (j a) (hj' a) _ y.1 y.2]
      · split_ifs
        · exact h _ _
        · exact V.l_prime.pos
      · intro a' _ ha
        exact dg_apply_of_notMem _ _ _ fun y' h' => ha (hj _ _ _ _ h').symm
      · simp
    · rw [Finset.sum_eq_zero fun a _ => dg_apply_of_notMem _ _ _ fun y' h' => hx' ⟨a, y', h'⟩]
      exact V.l_prime.pos
end GlobalTheory.MonBlock
