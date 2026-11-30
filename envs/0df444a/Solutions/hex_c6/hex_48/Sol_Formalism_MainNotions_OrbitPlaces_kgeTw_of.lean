-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.kgeTw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:45.793898+00:00
-- url     : https://prove2.me/submissions/32908d48-fb40-4bfb-aa0e-5a3ab5b99edb

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_6c.hex_61.Thm_Formalism_MainNotions_OrbitPlaces_val_nat_nonneg
import Theorems.hex_c3.hex_58.Thm_Formalism_MainNotions_OrbitPlaces_val_coprime
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul
import Theorems.hex_ec.hex_bb.Thm_Formalism_MainNotions_OrbitPlaces_p_ne
import Theorems.hex_4e.hex_c2.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_pow
import Theorems.hex_34.hex_fd.Thm_Formalism_MainNotions_OrbitPlaces_norm_le_iff
import Theorems.hex_30.hex_d5.Thm_Formalism_MainNotions_OrbitPlaces_le_vAdd_of_norm_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {Dx : DivX D} {T : TwForms D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (E : KerEnt D Dx T) (hU : E.UnUnit) (hR : KmapRat E) {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
    (hUs : DV.Used D μ) (hL : LevFree Dx u μ w) {i : ℕ} (hi : i < D.R.m) {B : ℝ} (hE : EntK E u μ w i B) {n : ℕ} (hn : n ≠ 0)
    (hdiv : ∀ c, Nat.card ((D.chTw u μ).stab i c) ∣ n)
    (hF : ∀ φ ∈ (T.fm u μ).Fi i, (D.chTw u μ).K i φ ∈ (T.fm u μ).Fi (i + 1)) :
    KGeTw T u μ w i (B - (padicValNat (D.what₂.places.resChar w) n : ℝ)) := by
  intro x hx
  obtain ⟨hFi, hv⟩ := (E.lat_S u μ w hL i hi ((T.fm u μ).emb i x)).1 ⟨x, Submodule.subset_span hx, rfl⟩
  choose v hvev hvint using hv
  choose v' hv' using fun c c' => hR u μ w hUs hL i hi c c' (v c)
  have hP1 : (1 : ℝ) < ((D.what₂.places.resChar w : ℕ) : ℝ) := by exact_mod_cast (D.what₂.places.resChar_prime w).one_lt
  have hP0 : (0 : ℝ) < ((D.what₂.places.resChar w : ℕ) : ℝ) := lt_trans one_pos hP1

  have hB : ∀ c c' I, ‖E.prT u μ w i c' (v' c c') I‖ ≤ ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-B) := by
    intro c c' I
    rw [E.kform u μ w hL i hi c c' (v c) (v' c c') (hv' c c') I, norm_mul, hU u μ w hL i hi c c', one_mul]
    obtain ⟨cf, hcf, heq⟩ := hE c c' I
    have heq' : KM.applyAt0 (D.R.N i) (D.R.N (i + 1)) (D.what₂.places.resChar w) (E.Th u μ w i c c')
        (KM.Gxz (D.R.N i) (D.R.N (i + 1)) (nuD D u i) I) = cf.sum fun J a =>
          a • MvPolynomial.map (Int.castRingHom ℂ_[D.what₂.places.resChar w]) (KM.nablaX (D.R.N i) (nuD D u i) J) := heq
    rw [heq', Finsupp.sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hP0.le _) fun J _ => ?_
    rw [map_smul, smul_eq_mul, norm_mul]
    calc ‖cf J‖ * _ ≤ ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-B) * 1 :=
          mul_le_mul (hcf J) (hvint c J) (norm_nonneg _) (Real.rpow_nonneg hP0.le _)
      _ = _ := mul_one _

  obtain ⟨a, hav⟩ := D.what₂.places.val_surj w ⌈ur D w B⌉
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hav
    exact WithTop.top_ne_coe hav
  have hva : vAdd (D.plEq w) a = ⌈ur D w B⌉ := by
    rw [D.val_eq w _ ha0] at hav
    exact WithTop.coe_injective hav
  have hBa : ∀ c c' I, ‖E.iL w a⁻¹‖ * ‖E.prT u μ w i c' (v' c c') I‖ ≤ 1 := by
    intro c c' I
    obtain ⟨b0, hb0⟩ := E.prT_val u μ w hL i hi c' (v' c c') I
    have han : 0 < ‖E.iL w a‖ := norm_pos_iff.2 ((map_ne_zero (E.iL w)).2 ha0)
    rw [map_inv₀, norm_inv, hb0, inv_mul_le_iff₀ han, mul_one]
    by_cases hb : b0 = 0
    · rw [hb, map_zero, norm_zero]; exact han.le
    · refine (norm_le_iff w (E.iL w) (E.iL_int w) hb ha0).2 ?_
      have h1 := le_vAdd_of_norm_le w (E.iL w) (E.iL_int w) hb (hb0 ▸ hB c c' I)
      rw [hva]
      exact Int.ceil_le.2 h1

  have hpp := D.what₂.places.resChar_prime w
  obtain ⟨k, hk⟩ : ∃ k, k = padicValNat (D.what₂.places.resChar w) n := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = n / D.what₂.places.resChar w ^ n.factorization (D.what₂.places.resChar w) := ⟨_, rfl⟩
  have hfac : n.factorization (D.what₂.places.resChar w) = k := by rw [hk, Nat.factorization_def n hpp]
  have hprod : D.what₂.places.resChar w ^ k * n' = n := by
    rw [hn', ← hfac]; exact Nat.ordProj_mul_ordCompl_eq_self n _
  have hcop : Nat.Coprime n' (D.what₂.places.resChar w) := by
    rw [hn']; exact (Nat.coprime_ordCompl hpp hn).symm
  have hn'0 : n' ≠ 0 := by rintro rfl; simp at hprod; exact hn hprod.symm
  have hcard : ∀ c, Nat.card ((D.chTw u μ).stab i c) ≠ 0 := fun c => Nat.card_pos.ne'
  have hq : ∀ c, n / Nat.card ((D.chTw u μ).stab i c) * Nat.card ((D.chTw u μ).stab i c) =
      D.what₂.places.resChar w ^ k * n' := fun c => by
    rw [hprod]; exact Nat.div_mul_cancel (hdiv c)
  have hq0 : ∀ c, n / Nat.card ((D.chTw u μ).stab i c) ≠ 0 := fun c h0 => by
    have := hq c; rw [h0, zero_mul, hprod] at this; exact hn this.symm
  let r : (D.chTw u μ).cls i → D.what₂.LL := fun c =>
    ((n / Nat.card ((D.chTw u μ).stab i c) : ℕ) : D.what₂.LL) * ((n' : ℕ) : D.what₂.LL)⁻¹
  have hr : ∀ c, r c ∈ intW D.what₂.places w := fun c => by
    show (0 : WithTop ℤ) ≤ D.what₂.places.val w (r c)
    rw [AddValuation.map_mul, AddValuation.map_inv, val_coprime w n' hcop, neg_zero, add_zero]
    exact val_nat_nonneg w _
  let pk : D.what₂.LL := ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k
  have hpk : pk ≠ 0 := pow_ne_zero _ (p_ne w)
  have hwt : ∀ c, (D.chTw u μ).wt i c = D.what₂.embLL (pk⁻¹ * r c) := fun c => by
    have e1 : ((n / Nat.card ((D.chTw u μ).stab i c) : ℕ) : ℂ) * ((Nat.card ((D.chTw u μ).stab i c) : ℕ) : ℂ) =
        ((D.what₂.places.resChar w : ℕ) : ℂ) ^ k * ((n' : ℕ) : ℂ) := by exact_mod_cast hq c
    have c1 : ((Nat.card ((D.chTw u μ).stab i c) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hcard c)
    have c2 : ((n / Nat.card ((D.chTw u μ).stab i c) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hq0 c)
    have c3 : ((D.what₂.places.resChar w : ℕ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hpp.ne_zero)
    have c4 : ((n' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn'0
    show (((Nat.card ((D.chTw u μ).stab i c) : ℕ) : ℂ))⁻¹ = _
    simp only [pk, r, map_mul, map_inv₀, map_pow, map_natCast]
    field_simp
    linear_combination (-1 : ℂ) * e1
  let b : D.what₂.LL := a * pk⁻¹
  have hb0 : b ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hpk)
  let V' : ∀ c' : (D.chTw u μ).cls (i + 1), E.VQ u μ (i + 1) c' := fun c' => ∑ c, (r c * a⁻¹) • v' c c'
  let ψ : (D.chTw u μ).cls (i + 1) → (D.chTw u μ).Y (i + 1) → ℂ := fun c' => E.ev u μ (i + 1) c' (V' c')
  have hK : (D.chTw u μ).K i ((T.fm u μ).emb i x) = D.what₂.embLL b • ψ := by
    funext c'
    show ∑ c, (D.chTw u μ).wt i c • (D.chTw u μ).Kmap i c c' ((T.fm u μ).emb i x c) =
      D.what₂.embLL b • E.ev u μ (i + 1) c' (∑ c, (r c * a⁻¹) • v' c c')
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hvev c, ← hv' c c', hwt c, LinearMap.map_smulₛₗ, smul_smul, ← map_mul]
    congr 2
    simp only [b]
    field_simp
  have hbC : D.what₂.embLL b ≠ 0 := (map_ne_zero D.what₂.embLL).2 hb0
  have hψF : ψ ∈ (T.fm u μ).Fi (i + 1) := by
    have : ψ = (D.what₂.embLL b)⁻¹ • (D.chTw u μ).K i ((T.fm u μ).emb i x) := by
      rw [hK, smul_smul, inv_mul_cancel₀ hbC, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (hF _ hFi)
  have hV' : ∀ c' I, ‖E.prT u μ w i c' (V' c') I‖ ≤ 1 := by
    intro c' I
    show ‖E.prT u μ w i c' (∑ c, (r c * a⁻¹) • v' c c') I‖ ≤ 1
    rw [map_sum, Finset.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun c _ => ?_
    rw [LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, norm_mul, mul_assoc]
    calc ‖E.iL w (r c)‖ * (‖E.iL w a⁻¹‖ * ‖E.prT u μ w i c' (v' c c') I‖) ≤ 1 * 1 :=
          mul_le_mul ((E.iL_int w _).1 (hr c)) (hBa c c' I) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = 1 := mul_one _
  obtain ⟨z, hz, hzψ⟩ := (E.levelFree_lattice_condition u μ w hL i hi ψ).2 ⟨hψF, fun c' => ⟨V' c', rfl, hV' c'⟩⟩
  refine ⟨b • z, ?_, b, z, hz, rfl, Or.inr ?_⟩
  · rw [LinearMap.map_smulₛₗ, hzψ, hK]
  · have h1 : ur D w B ≤ (vAdd (D.plEq w) a : ℝ) := by rw [hva]; exact Int.le_ceil _
    have h2 : vAdd (D.plEq w) a = vAdd (D.plEq w) b + (k : ℤ) * (D.what₂.places.ramIdx w : ℤ) := by
      rw [← vAdd_pow w k, ← vAdd_mul w hb0 hpk]
      congr 1
      simp only [b]; rw [mul_assoc, inv_mul_cancel₀ hpk, mul_one]
    rw [← hk]
    have h3 : (vAdd (D.plEq w) a : ℝ) = (vAdd (D.plEq w) b : ℝ) + (k : ℝ) * (D.what₂.places.ramIdx w : ℝ) := by
      exact_mod_cast h2
    unfold ur at h1 ⊢
    nlinarith [h1, h3]
end Formalism.MainNotions.OrbitPlaces
