-- Prove2me | solution 1 for GlobalTheory.OrderEval.exists_low_coeff_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:54.480268+00:00
-- url     : https://prove2.me/submissions/4ebbb468-65b3-48c8-971a-cba403f53e28

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSubDvdChoosePrimePowOfLtStatement
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffAevalOneAddXPowSubOneNeZeroStatement
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotDvdCoeffAevalOneAddXPowSubOneStatement
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOneStatement
import Definitions.hex_94.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLowCoeffNotDvdOfCongrMulStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExponentStrictlyLeastWeightStatement
import Definitions.hex_f3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitFamilyOfFiniteCoefficientsStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDetermina
import Theorems.hex_11.hex_1b.Thm_GlobalTheory_OrderEval_pow_sub_one_mem_lowIdeal
import Theorems.hex_68.hex_14.Thm_GlobalTheory_OrderEval_coeff_zero_subst
import Theorems.hex_3f.hex_ca.Thm_GlobalTheory_OrderEval_map_subst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_21.hex_5b.Thm_P2M_GlobalTheory_T_coeff_aeval_one_add_X_pow_sub_one_ne_zero__677c239f9cf3
import Theorems.hex_d7.hex_9d.Thm_P2M_GlobalTheory_T_exists_low_coeff_not_dvd_of_congr_mul__eb8d4b502871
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
open scoped BigOperators
open GlobalTheory GlobalTheory.OrderEval
namespace GlobalTheory.OrderEval
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) (l : ℕ) (hl : l.Prime)
    (hd : ϖ ∣ (l : O)) (R nmax V s : ℕ) :
    ∃ E W : ℕ, ∀ e : Fin R ⊕ Fin R → ℕ, (∀ i, e (Sum.inl i) ≤ s) → (∀ i, E ≤ e (Sum.inr i)) →
      ∀ M, E ≤ M → ∀ v, v ≤ V → ∀ f Dd g : MvPolynomial (Fin R ⊕ Fin R) O,
      f - Dd * g ∈ Ideal.span (Set.range (fun i : Fin R =>
        (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin R ⊕ Fin R) O)) ∪
        Set.range (fun i : Fin R => (1 + MvPolynomial.X (Sum.inl i)) ^ (l ^ M) - 1)) →
      ¬ ϖ ^ (v + 1) ∣ g.coeff 0 →
      ∀ (u : MvPolynomial (Fin R ⊕ Fin R) (IsLocalRing.ResidueField O)) (n : Fin R → ℕ),
      u.coeff 0 ≠ 0 → (∀ i, n i ≤ nmax) →
      Dd.map (IsLocalRing.residue O) - u * ∏ i, MvPolynomial.X (Sum.inl i) ^ n i ∈
        Ideal.span (Set.range fun q => (MvPolynomial.X q :
          MvPolynomial (Fin R ⊕ Fin R) (IsLocalRing.ResidueField O)) ^ (l ^ M)) →
      ∃ w ≤ W, ¬ ϖ ^ (v + 1) ∣
        (MvPolynomial.aeval (fun q => (1 + Polynomial.X : Polynomial O) ^ (l ^ e q) - 1)
          f).coeff w := by
  set m₀ := R * (nmax * l ^ s) with hm₀
  refine ⟨V + 1 + (V + 1) * m₀, (V + 1) * m₀, ?_⟩
  intro e he1 he2 M hM v hv f Dd g hf hg u n hu hn hD
  set S : MvPolynomial (Fin R ⊕ Fin R) O →ₐ[O] Polynomial O :=
    MvPolynomial.aeval (fun q => (1 + Polynomial.X : Polynomial O) ^ (l ^ e q) - 1) with hS
  have hvm : (v + 1) * m₀ ≤ (V + 1) * m₀ := Nat.mul_le_mul_right _ (by omega)
  have hmem : S (f - Dd * g) ∈ lowIdeal (ϖ ^ (V + 1)) ((V + 1) * m₀) := by
    refine (Ideal.span_le (I := (lowIdeal (ϖ ^ (V + 1)) ((V + 1) * m₀)).comap S)).2 ?_ hf
    rintro p (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change S _ ∈ lowIdeal _ _
      simp only [hS, MvPolynomial.aeval_X]
      exact pow_sub_one_mem_lowIdeal ϖ l hl hd _ _ _ (he2 i)
    · change S _ ∈ lowIdeal _ _
      simp only [hS, map_sub, map_pow, map_add, map_one, MvPolynomial.aeval_X, add_sub_cancel]
      rw [← pow_mul, ← pow_add]
      exact pow_sub_one_mem_lowIdeal ϖ l hl hd _ _ _ (by omega)
  haveI : Fact l.Prime := ⟨hl⟩
  have hl0 : (l : IsLocalRing.ResidueField O) = 0 := by
    rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]
    exact fun h => hϖ.not_isUnit (isUnit_of_dvd_unit hd h)
  haveI : CharP (IsLocalRing.ResidueField O) l := (CharP.charP_iff_prime_eq_zero hl).2 hl0
  have hw : ∑ q, Sum.elim n (fun _ => 0) q * l ^ e q ≤ m₀ := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    calc _ ≤ (Finset.univ : Finset (Fin R)).card • (nmax * l ^ s) := by
          apply Finset.sum_le_card_nsmul
          intro i _
          exact Nat.mul_le_mul (hn i) (Nat.pow_le_pow_right hl.pos (he1 i))
      _ = m₀ := by simp [hm₀]
  have hlt : m₀ < l ^ M := by
    have h1 : M < l ^ M := Nat.lt_pow_self hl.one_lt
    have h2 : m₀ ≤ (V + 1) * m₀ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4 := GlobalTheory.T.coeff_aeval_one_add_X_pow_sub_one_ne_zero' (IsLocalRing.ResidueField O) (Fin R ⊕ Fin R) l M
    (Dd.map (IsLocalRing.residue O)) u (Sum.elim n (fun _ => 0)) e hu
    (by simpa [Fintype.prod_sum_type] using hD) (hw.trans_lt hlt)
  rw [← map_subst, Polynomial.coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit] at h4
  obtain ⟨i, hi, h5⟩ := GlobalTheory.T.exists_low_coeff_not_dvd_of_congr_mul' O ϖ hϖ (S Dd : Polynomial O) (S g : Polynomial O)
    (S f : Polynomial O) m₀ v (V + 1) ((V + 1) * m₀)
    ⟨_, hw, by rw [Polynomial.coeff_coe]; exact h4⟩
    (by rw [Polynomial.coeff_coe, hS, coeff_zero_subst]; exact hg) (by omega) hvm
    (by
      intro i hi
      rw [← Polynomial.coe_mul, ← Polynomial.coe_sub, Polynomial.coeff_coe, ← map_mul, ← map_sub]
      exact hmem i hi)
  rw [Polynomial.coeff_coe] at h5
  exact ⟨i, hi.trans hvm, h5⟩
end GlobalTheory.OrderEval
