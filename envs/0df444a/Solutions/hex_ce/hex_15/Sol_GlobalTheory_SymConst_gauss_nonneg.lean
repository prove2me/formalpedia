-- Prove2me | solution 1 for GlobalTheory.SymConst.gauss_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:46:00.557311+00:00
-- url     : https://prove2.me/submissions/db9fc751-1c2f-4de0-82da-1beba9ee6c99

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_7f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumQuotientNonnegOfSwapConj
import Definitions.hex_cd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PullEqGaussSmulIntertwiner
import Definitions.hex_fb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryThetaConstantEqInverseDeterminantPhase
import Theorems.hex_02.hex_87.Thm_GlobalTheory_SymConst_ex_add
import Theorems.hex_51.hex_5e.Thm_GlobalTheory_SymConst_ex_int
import Theorems.hex_d9.hex_5c.Thm_GlobalTheory_SymConst_ex_congr
import Theorems.hex_14.hex_1d.Thm_GlobalTheory_SymConst_ex_neg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_UnitaryTheta_GaussPhase_ex_add
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_90.hex_60.Thm_GlobalTheory_finsum_quotient_nonneg_of_swap_conj
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SymConst
namespace GlobalTheory.SymConst
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : ∀ x y, H y x = (starRingEnd ℂ) (H x y)) (s : ℝ) (A : AddSubgroup V) (hFG : A.FG)
    (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℤ, (H x y).im = n)
    (hsd : ∀ x, (∀ y ∈ A, ∃ n : ℤ, (H x y).im = n) → x ∈ A)
    (hq : ∀ x ∈ A, ∃ n : ℤ, s * (H x x).re = n)
    (hsemi : ∀ x ∈ A, ∀ y ∈ A, ∃ k : ℤ,
      s * (H (x + y) (x + y)).re = s * (H x x).re + s * (H y y).re - (H x y).im + 2 * k)
    (a C : V →ₗ[ℂ] V) (ha : ∀ x y, H (a x) (a y) = H x y)
    (hC : ∀ x, C (x - a x) = (1 / 2 : ℂ) • (x + a x)) (hsurj : ∀ x, ∃ z, x = z - a z)
    (m : ℕ) (hm0 : 0 < m) (hm : ∀ x ∈ A, ∃ y ∈ A, a y ∈ A ∧ m • x = y - a y)
    (P S L B : V →ₗ[ℂ] V) (hPS : ∀ x ∈ A, P x ∈ A ∧ S x ∈ A) (hPP : ∀ x, P (P x) = P x)
    (hPH : ∀ x y, H (P x) y = H x (P y)) (hSS : ∀ x, S (S x) = x) (hSH : ∀ x y, H (S x) (S y) = H x y)
    (hSP : ∀ x, S (P x) = S x - P (S x)) (hPa : ∀ x, P (a x) = a (P x)) (hSa : ∀ x, S (a x) = a (S x))
    (hLB : ∀ x ∈ A, L x ∈ A ∧ B x ∈ A) (hLa : ∀ x, L (a x) = a (L x)) (hLP : ∀ x, L (P x) = P (L x))
    (hLH : ∀ x y, H (L x) (L y) = -H x y + (4 * m : ℕ) * H (B x) y) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ᶠ q : A ⧸ (subLa m A).addSubgroupOf A,
      (-1 : ℂ) ^ (round (s * (H ((q.out : A) : V) ((q.out : A) : V)).re)) *
        Complex.exp (-(Real.pi : ℂ) * H (C ((q.out : A) : V)) ((q.out : A) : V)) = r := by
  have hcomm : ∀ Q : V →ₗ[ℂ] V, (∀ x, Q (a x) = a (Q x)) → ∀ x, Q (C x) = C (Q x) := by
    intro Q hQ x
    obtain ⟨z, rfl⟩ := hsurj x
    rw [hC, map_sub, hQ, hC, map_smul, map_add, hQ]
  have hskew : ∀ x y, H (C x) y = -H x (C y) := by
    intro x y
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨w, rfl⟩ := hsurj y
    rw [hC, hC]
    simp [ha, Complex.conj_ofNat]
    ring
  have him : ∀ x y, (H y x).im = -(H x y).im := fun x y => by rw [hH x y]; simp
  have hre : ∀ x y, (H y x).re = (H x y).re := fun x y => by rw [hH x y]; simp
  have him0 : ∀ x, (H x x).im = 0 := fun x => by have := him x x; linarith
  have hCim : ∀ x y, (H (C x) y).im = (H (C y) x).im := fun x y => by
    rw [hskew x y, him x (C y)]; simp
  have hCre : ∀ x, (H (C x) x).re = 0 := fun x => by
    have h1 := congrArg Complex.re (hskew x x)
    rw [Complex.neg_re, hre (C x) x] at h1
    linarith
  have hmem : ∀ w : A, w ∈ (subLa m A).addSubgroupOf A ↔ ∃ v ∈ A, m • v = (w : V) := fun w => by
    simp [AddSubgroup.mem_addSubgroupOf, subLa]
  haveI : AddGroup.FG A := (AddGroup.fg_iff_addSubgroup_fg A).2 hFG
  haveI : Finite (A ⧸ (subLa m A).addSubgroupOf A) := by
    refine AddCommGroup.finite_of_fg_torsion _ fun q => ?_
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm0, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hmem]
      exact ⟨x, x.2, rfl⟩
  let ψ : V → ℝ := fun x => s * (H x x).re - (H (C x) x).im
  have hφ : ∀ x : A, (-1 : ℂ) ^ (round (s * (H (x : V) (x : V)).re)) *
      Complex.exp (-(Real.pi : ℂ) * H (C (x : V)) (x : V)) = ex (ψ x) := by
    intro x
    obtain ⟨n, hn⟩ := hq x x.2
    simp only [ψ]
    rw [hn, round_intCast, sub_eq_add_neg, ex_add, ex_int, ex]
    congr 2
    rw [← Complex.re_add_im (H (C x) x), hCre]
    simp
    ring
  simp only [hφ]
  have res : ∀ Q : V →ₗ[ℂ] V, (∀ x ∈ A, Q x ∈ A) → ∃ Q' : A →+ A, ∀ x : A, (Q' x : V) = Q x := fun Q hQ =>
    ⟨(Q.toAddMonoidHom.comp A.subtype).codRestrict A fun x => hQ x x.2, fun _ => rfl⟩
  obtain ⟨P', hP'⟩ := res P fun x hx => (hPS x hx).1
  obtain ⟨S', hS'⟩ := res S fun x hx => (hPS x hx).2
  obtain ⟨L', hL'⟩ := res L fun x hx => (hLB x hx).1
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  refine GlobalTheory.finsum_quotient_nonneg_of_swap_conj A _ (fun x : A => ex (ψ x))
    P' S' L' ?_ ?_ ?_ (fun x => Subtype.ext (by simp [hP', hPP])) (fun x => Subtype.ext (by simp [hS', hSS]))
    (fun x => Subtype.ext (by simp [hP', hS', hSP])) (fun x => Subtype.ext (by simp [hP', hL', hLP])) ?_ ?_ ?_
  · intro x w hw
    obtain ⟨v, hv, hvw⟩ := (hmem w).1 hw
    obtain ⟨y, hy, hay, hyv⟩ := hm v hv
    have hw' : (w : V) = y - a y := hvw.symm.trans hyv
    obtain ⟨k1, h1⟩ := hsemi x x.2 w w.2
    obtain ⟨k2, h2⟩ := hsemi w w.2 _ hay
    obtain ⟨k3, h3⟩ := hint x x.2 y hy
    have e1 : (w : V) + a y = y := by rw [hw']; abel
    rw [e1, ha] at h2
    have e2 : (H (C w) x).im = -((H x y).im + (H x (a y)).im) / 2 := by
      rw [hw', hC, him y x, him (a y) x]; simp; ring
    have e3 : (H (C w) w).im = -(H y (a y)).im := by
      have := him y (a y)
      rw [hw', hC]; simp [ha, him0]; linarith
    have e4 : (H w (a y)).im = (H y (a y)).im := by rw [hw']; simp [him0]
    have e5 : (H x w).im = (H x y).im - (H x (a y)).im := by rw [hw']; simp
    have e6 : (H (C (x + w)) (x + w)).im = (H (C x) x).im + (H (C w) w).im + 2 * (H (C w) x).im := by
      have := hCim x w
      simp; linarith
    obtain ⟨k4, h4⟩ := hint x x.2 _ hay
    obtain ⟨k5, h5⟩ := hint y hy _ hay
    refine ex_congr (k1 - k2 + k4 + k5) ?_
    simp only [ψ, AddSubgroup.coe_add]
    push_cast
    linarith
  · intro w hw
    obtain ⟨v, hv, hvw⟩ := (hmem w).1 hw
    exact ⟨(hmem _).2 ⟨P v, (hPS v hv).1, by rw [hP', ← hvw, map_nsmul]⟩,
      (hmem _).2 ⟨S v, (hPS v hv).2, by rw [hS', ← hvw, map_nsmul]⟩⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨v, hv, hvw⟩ := (hmem _).1 hx
      rw [hL'] at hvw
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      refine (hmem _).2 ⟨(m : ℂ)⁻¹ • (x : V), hsd _ fun y hy => ?_, ?_⟩
      · obtain ⟨k1, h1⟩ := hint v hv _ (hLB y hy).1
        obtain ⟨k2, h2⟩ := hint _ (hLB x x.2).2 y hy
        have h3 := congrArg Complex.im (hLH x y)
        rw [← hvw] at h3
        simp at h3
        refine ⟨4 * k2 - k1, ?_⟩
        have : ((m : ℂ))⁻¹ = ((m⁻¹ : ℝ) : ℂ) := by simp
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, this, Complex.im_ofReal_mul]
        push_cast
        field_simp
        rw [h1, h2] at h3
        linarith
      · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hmC, one_smul]
    · intro hx
      obtain ⟨v, hv, hvw⟩ := (hmem _).1 hx
      exact (hmem _).2 ⟨L v, (hLB v hv).1, by rw [hL', ← hvw, map_nsmul]⟩
  · intro x
    rw [← ex_add]
    congr 1
    simp only [ψ, AddSubgroup.coe_sub, hP']
    have e1 : H (P x) (P x) = H x (P x) := by rw [hPH, hPP]
    have e2 : H (C (P x)) (P x) = H (C x) (P x) := by rw [← hcomm P hPa, hPH, hPP]
    have e3 : H (C (P x)) x = H (C x) (P x) := by rw [← hcomm P hPa, hPH]
    have e4 := hPH x x
    simp only [map_sub, LinearMap.sub_apply, e1, e2, e3, e4, Complex.sub_re, Complex.sub_im]
    ring
  · intro x
    simp only [ψ, hS']
    rw [← hcomm S hSa, hSH, hSH]
  · intro x
    rw [← ex_neg]
    simp only [ψ, hL']
    rw [← hcomm L hLa, hLH, hLH]
    obtain ⟨y, hy, hay, hyv⟩ := hm x x.2
    have e1 : (2 * m : ℂ) • C x = y + a y := by
      have := hC y
      rw [← hyv, ← Nat.cast_smul_eq_nsmul ℂ, map_smul] at this
      rw [mul_smul, this, smul_smul]; simp
    obtain ⟨k1, h1⟩ := hint _ (hLB _ (add_mem hy hay)).2 x x.2
    rw [← e1] at h1
    obtain ⟨k2, h2⟩ := hq _ (add_mem (hLB x x.2).2 x.2)
    obtain ⟨k3, h3⟩ := hq _ (hLB x x.2).2
    obtain ⟨k4, h4⟩ := hq _ x.2
    have e2 := hre (B x) x
    simp [e2] at h1 h2
    refine ex_congr (m * (k2 - k3 - k4) - k1) ?_
    simp
    rw [← h1, ← h2, ← h3, ← h4]
    ring
end GlobalTheory.SymConst
