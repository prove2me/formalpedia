-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.kerA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:30.740723+00:00
-- url     : https://prove2.me/submissions/c127ef81-ea68-43e7-85ec-d3f8ef638637

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_f7.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_WcompMulHomog
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a1.hex_61.Thm_UpperTheory_V_Alg_coeff_wcomp
import Theorems.hex_b5.hex_a3.Thm_UpperTheory_V_Alg_wcomp_mem
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
section SlopeTestRemainingChoices
open MvPowerSeries
private theorem wcomp_mul_homog (O : Type) [CommRing O] {σ X : Type} [AddCommGroup X] (wt : σ → X)
    {w : X} {e : MvPowerSeries σ O} (he : e ∈ wtPart O wt w) (G : MvPowerSeries σ O) (j : X) :
    wcomp O wt j (G * e) = wcomp O wt (j - w) G * e := by
  classical
  ext n
  rw [coeff_wcomp, coeff_mul, coeff_mul]
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    by_cases h2 : Finsupp.weight wt p.2 = w
    · rw [coeff_wcomp, if_pos]
      rw [← h, ← hp', map_add, h2, add_sub_cancel_right]
    · rw [he _ h2, mul_zero, mul_zero]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    by_cases h2 : Finsupp.weight wt p.2 = w
    · rw [coeff_wcomp, if_neg, zero_mul]
      intro h1
      apply h
      rw [← hp', map_add, h1, h2, sub_add_cancel]
    · rw [he _ h2, mul_zero]
private theorem span_coeffs {O R X κ N : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup X]
    (W : WPres O X R) [Fintype κ] (g : κ → R) (c : κ → X) (hg : ∀ i, g i ∈ W.part (c i)) (u : N → X)
    (B : Submodule O R) (hB : ∀ n i, W.part (u n - c i) ≤ B) (x : R) (hx' : x ∈ ⨆ n, W.part (u n))
    (hx : x ∈ Ideal.span (Set.range g)) : ∃ a : κ → R, (∀ i, a i ∈ B) ∧ x = ∑ i, a i * g i := by
  classical
  have hg' : ∀ i, ∃ e ∈ wtPart O W.wt (c i), W.π e = g i := fun i => hg i
  choose e he heg using hg'
  have hl : ∃ f, W.π f = x ∧ ∃ s : Finset X, (∀ j ∈ s, ∃ n, u n = j) ∧
      ∀ n, Finsupp.weight W.wt n ∉ s → coeff n f = 0 := by
    refine Submodule.iSup_induction (fun n => W.part (u n))
      (motive := fun z : R => ∃ f, W.π f = z ∧ ∃ s : Finset X, (∀ j ∈ s, ∃ n, u n = j) ∧
        ∀ n, Finsupp.weight W.wt n ∉ s → coeff n f = 0) hx' ?_ ?_ ?_
    · rintro i _ ⟨f, hf, rfl⟩
      exact ⟨f, rfl, {u i}, fun j hj => ⟨i, (Finset.mem_singleton.1 hj).symm⟩,
        fun n hn => hf n (by simpa using hn)⟩
    · exact ⟨0, map_zero _, ∅, by simp, fun n _ => map_zero _⟩
    · rintro a b ⟨f, hf, s, ht, hs⟩ ⟨f', hf', s', ht', hs'⟩
      refine ⟨f + f', by rw [map_add, hf, hf'], s ∪ s', fun j hj => ?_, fun n hn => ?_⟩
      · rcases Finset.mem_union.1 hj with h | h
        · exact ht j h
        · exact ht' j h
      · rw [Finset.mem_union, not_or] at hn
        rw [map_add, hs n hn.1, hs' n hn.2, add_zero]
  obtain ⟨f, hf, s, ht, hs⟩ := hl
  have hsum : f = ∑ j ∈ s, wcomp O W.wt j f := by
    ext n
    rw [map_sum]
    simp only [coeff_wcomp]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hs n h
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  choose G hG using fun i => W.surj (a i)
  have h1 : f - ∑ i, G i * e i ∈ RingHom.ker W.π := by
    rw [RingHom.mem_ker, map_sub, hf, ← ha, map_sum]
    simp [hG, heg]
  have key : ∀ j, W.π (wcomp O W.wt j f) = ∑ i, W.π (wcomp O W.wt (j - c i) (G i)) * g i := by
    intro j
    have h2 := W.homog _ h1 j
    rw [RingHom.mem_ker, map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wcomp_mul_homog O W.wt (he i), map_mul, heg]
  refine ⟨fun i => ∑ j ∈ s, W.π (wcomp O W.wt (j - c i) (G i)), fun i => ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => ?_
    obtain ⟨n, rfl⟩ := ht j hj
    exact hB n i ⟨_, wcomp_mem O W.wt _ _, rfl⟩
  · rw [← hf]
    conv_lhs => rw [hsum]
    rw [map_sum]
    simp only [key, Finset.sum_mul]
    exact Finset.sum_comm
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, (∀ f : M.A, M.toSS f = 0 ↔ f ∈ M.eqns.ideal) ∧ (∀ n (x : M.SS), x.1 ∈ M.sPart (0, n) → ∃ f ∈ M.gr n, M.toSS f = x) ∧ ∀ n, ∀ f ∈ M.gr n, (M.toSS f).1 ∈ M.sPart (0, n) := by
  intro Ω _ _ _ l _ c D _ M
  refine ⟨fun f => ⟨fun hf => ?_, fun hf => ?_⟩, ?_, ?_⟩
  · have h0 : (f : M.R) ∈ RingHom.ker M.π := congrArg Subtype.val hf
    rw [M.ker, ← Set.Sum.elim_range, ← Set.Sum.elim_range] at h0
    obtain ⟨a, ha, hfa⟩ := span_coeffs M.W (Sum.elim (Sum.elim M.F M.E) M.Z)
      (fun i => ((0 : ℤ), Sum.elim (Sum.elim (fun _ => (-1 : ℤ)) (fun _ => 1)) (fun _ => 0) i))
      (by
        rintro ((i | i) | i)
        · exact M.hF i
        · exact M.hE i
        · exact (M.hZ i).1)
      (fun n : ℤ => ((0 : ℤ), n)) (Subalgebra.toSubmodule M.A)
      (fun n i x hx => M.aPart_le (n := n - Sum.elim (Sum.elim (fun _ => (-1 : ℤ)) (fun _ => 1)) (fun _ => 0) i)
        (by simpa [Model.aPart] using hx))
      f f.2 h0
    have hf' : f = ∑ i, (⟨a i, ha i⟩ : M.A) * Sum.elim (Sum.elim M.eqns.F M.eqns.E) M.eqns.Z i := by
      apply Subtype.ext
      rw [hfa, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl ?_
      rintro ((i | i) | i) - <;> rfl
    rw [hf']
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    rcases i with (i | i) | i
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inr ⟨i, rfl⟩
  · have hle : M.eqns.ideal ≤ RingHom.ker M.toSS := by
      refine Ideal.span_le.2 fun x hx => ?_
      have hk : (x : M.R) ∈ RingHom.ker M.π := by
        rw [M.ker]
        refine Ideal.subset_span ?_
        rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact i.elim0
        · exact Or.inl (Or.inr ⟨i, rfl⟩)
        · exact i.elim0
        · exact Or.inr ⟨i, rfl⟩
      exact Subtype.ext hk
    exact hle hf
  · rintro n x ⟨f, hf, hfx⟩
    exact ⟨⟨f, M.aPart_le (n := n) hf⟩, hf, Subtype.ext hfx⟩
  · intro n f hf
    exact ⟨f, hf, rfl⟩
end UpperTheory.V.GradeZeroInterpolatingElement
