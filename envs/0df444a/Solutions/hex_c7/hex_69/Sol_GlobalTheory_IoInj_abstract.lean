-- Prove2me | solution 1 for GlobalTheory.IoInj.abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:15:34.988573+00:00
-- url     : https://prove2.me/submissions/e9b05b31-a02c-4a62-ab60-fac42fa8f94b

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Theorems.hex_61.hex_a4.Thm_GlobalTheory_IoInj_idem_eq_zero
import Theorems.hex_5c.hex_00.Thm_GlobalTheory_IoInj_mem_jac_of_pow
import Theorems.hex_4c.hex_5e.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_mem_jac_of_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_ff.hex_94.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_mem_jac_of_pow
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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



set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries
variable {A E B W ι : Type} [CommRing A] [CommRing E] [CommRing B] [CommRing W] [Fintype ι]
namespace GlobalTheory.IoInj
theorem _root_.solution (j : A →+* E) (f : E →+* W) (g : A →+* B) (c : B →+* W) (hcomm : ∀ a, f (j a) = c (g a))
    (p : ℕ) (t π U : A) (n : ℕ) (hU : IsUnit U) (hp : (p : A) = U * t ^ (n + 1))
    (e : ι → A) (hee : ∀ i, e i * e i = e i) (hsum : ∑ i, e i = 1)
    (dich : ∀ a i, (∃ b, e i * a = t * b) ∨ ∃ (b : A) (k : ℕ) (u : A), IsUnit u ∧
      e i * a = t * b + π ^ k * u * e i)
    (hA : ∀ a : ℕ → A, (∀ k k', k ≤ k' → (p : A) ^ k ∣ a k - a k') → ∃ L, ∀ k, (p : A) ^ k ∣ a k - L)
    (hπ : IsUnit (j π)) (hE : IsAdicComplete (Ideal.span {(p : E)}) E)
    (hdense : ∀ x : E, ∃ (a : A) (m : ℕ), x * j (π ^ m) - j a ∈ Ideal.span {(p : E) ^ 1})
    (hsat : ∀ (a : A) (k : ℕ), j a ∈ Ideal.span {(p : E) ^ k} → ∃ b, a = (p : A) ^ k * b)
    (hWJ : (p : W) ∈ Ideal.jacobson (⊥ : Ideal W)) (hWtf : ∀ x : W, (p : W) * x = 0 → x = 0)
    (hcs : ∀ (y : B) (x : W), c y = (p : W) * x → ∃ y', c y' = x)
    (hBJ : g π ∈ Ideal.jacobson (⊥ : Ideal B)) (hne : ∀ i, f (j (e i)) ≠ 0) :
    Function.Injective f ∧ (∀ x, IsUnit (f x) → IsUnit x) ∧
      (∀ (x : E) (y : W), f x = (p : W) * y → ∃ x', x = (p : E) * x') ∧
      ∀ x : E, (∃ y, c y = f x) → ∃ a, j a = x := by
  classical
  have hpE : (p : E) = j U * j t ^ (n + 1) := by rw [← map_natCast j, hp]; simp
  have hpW : (p : W) = f (j U) * f (j t) ^ (n + 1) := by rw [← map_natCast f, hpE]; simp
  have hUE : IsUnit (j U) := hU.map j
  have hUW : IsUnit (f (j U)) := hUE.map f
  have htW : f (j t) ∈ Ideal.jacobson (⊥ : Ideal W) := mem_jac_of_pow hUW (hpW ▸ hWJ) (by omega)
  have htE : j t ∈ Ideal.jacobson (⊥ : Ideal E) := by
    refine mem_jac_of_pow hUE (n := n + 1) ?_ (by omega)
    rw [← hpE]
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
  have hsep : ∀ x : E, (∀ k, (p : E) ^ k ∣ x) → x = 0 := by
    intro x hx
    apply IsHausdorff.haus hE.toIsHausdorff
    intro k
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hx k
  have htp : ∀ k, (p : E) ^ k ∣ j t ^ ((n + 1) * k) := by
    intro k
    rw [hpE, pow_mul]
    exact pow_dvd_pow_of_dvd (hUE.mul_left_dvd.mpr dvd_rfl) k
  have httf : ∀ x : W, f (j t) * x = 0 → x = 0 := by
    intro x hx
    apply hWtf
    rw [hpW]
    linear_combination f (j U) * f (j t) ^ n * hx
  have hne' : ∀ i, ¬ f (j t) ∣ f (j (e i)) := by
    rintro i ⟨w, hw⟩
    apply hne i
    apply idem_eq_zero
    · rw [← map_mul, ← map_mul, hee]
    · rw [hw]; exact Ideal.mul_mem_right _ _ htW
  have hd : ∀ x : E, ∃ (a : A) (m : ℕ) (z : E), x * j π ^ m = j a + j t * z := by
    intro x
    obtain ⟨a, m, h⟩ := hdense x
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
    refine ⟨a, m, j U * j t ^ n * z, ?_⟩
    rw [pow_one, hpE, map_pow] at hz
    linear_combination hz
  obtain ⟨πi, hπi⟩ := hπ.exists_right_inv
  have hπm : ∀ m : ℕ, j π ^ m * πi ^ m = 1 := fun m => by rw [← mul_pow, hπi, one_pow]

  have key1 : ∀ x : E, f (j t) ∣ f x → j t ∣ x := by
    intro x hx
    obtain ⟨a, m, z, h⟩ := hd x
    have ha : f (j t) ∣ f (j a) := by
      have : f (j a) = f x * f (j π) ^ m - f (j t) * f z := by
        have := congrArg f h
        simp only [map_mul, map_add, map_pow] at this
        linear_combination -this
      rw [this]
      exact dvd_sub (hx.mul_right _) (dvd_mul_right _ _)
    have h2 : ∀ i, t ∣ e i * a := by
      intro i
      rcases dich a i with h | ⟨b, k, u, hu, hb⟩
      · exact h
      · exfalso
        apply hne' i
        have h3 := congrArg (fun x => f (j x)) hb
        simp only [map_mul, map_add, map_pow] at h3
        have h4 : IsUnit (f (j π) ^ k * f (j u)) := ((hπ.map f).pow k).mul ((hu.map j).map f)
        rw [← h4.dvd_mul_left]
        have : f (j π) ^ k * f (j u) * f (j (e i)) = f (j (e i)) * f (j a) - f (j t) * f (j b) := by
          linear_combination -h3
        rw [this]
        exact dvd_sub (ha.mul_left _) (dvd_mul_right _ _)
    have h5 : t ∣ a := by
      rw [← one_mul a, ← hsum, Finset.sum_mul]
      exact Finset.dvd_sum fun i _ => h2 i
    rw [← (hπ.pow m).dvd_mul_right, h]
    exact dvd_add (map_dvd j h5) (dvd_mul_right _ _)
  have key1' : ∀ (k : ℕ) (x : E), f (j t) ^ k ∣ f x → j t ^ k ∣ x := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      rintro x ⟨y, hy⟩
      obtain ⟨x', rfl⟩ := key1 x ⟨f (j t) ^ k * y, by rw [hy]; ring⟩
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih _ ⟨y, ?_⟩)
      rw [← sub_eq_zero]
      apply httf
      rw [map_mul] at hy
      linear_combination hy

  have key2 : ∀ x : E, (∃ y, c y = f x) → ∃ (a : A) (x' : E), x = j a + j t * x' ∧ ∃ y, c y = f x' := by
    rintro x ⟨y, hy⟩
    obtain ⟨a, m, z, h⟩ := hd x
    have h2 : ∀ i, ∃ b d, e i * a = t * b + π ^ m * d := by
      intro i
      rcases dich a i with ⟨b, h⟩ | ⟨b, k, u, hu, hb⟩
      · exact ⟨b, 0, by simp [h]⟩
      · by_cases hk : m ≤ k
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
          exact ⟨b, π ^ r * u * e i, by rw [hb]; ring⟩
        · exfalso
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hk)
          apply hne' i
          have h3 := congrArg (fun x => f (j x)) hb
          simp only [map_mul, map_add, map_pow] at h3
          have h4 := congrArg f h
          simp only [map_mul, map_add, map_pow] at h4
          obtain ⟨v, hv⟩ := hu.exists_right_inv
          have h5 : IsUnit (c (g π * (-(y * g π ^ r * g v)) + 1)) :=
            (Ideal.mem_jacobson_bot.mp hBJ _).map c
          simp only [map_mul, map_add, map_pow, map_neg, map_one, ← hcomm, hy] at h5
          have h6 : f (j u) * f (j v) = 1 := by rw [← map_mul, ← map_mul, hv, map_one, map_one]
          rw [← (h5.mul ((hπ.map f).pow k)).dvd_mul_left]
          refine ⟨-(f (j v)) * (f (j b) + f (j (e i)) * f z), ?_⟩
          linear_combination (-f (j v)) * h3 - f (j v) * f (j (e i)) * h4 - f (j π) ^ k * f (j (e i)) * h6
    choose b d hbd using h2
    have h5 : a = t * ∑ i, b i + π ^ m * ∑ i, d i := by
      rw [← one_mul a, ← hsum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hbd i
    have h6 : x = j (∑ i, d i) + j t * ((j (∑ i, b i) + z) * πi ^ m) := by
      rw [h5] at h
      simp only [map_mul, map_add, map_pow] at h
      linear_combination πi ^ m * h - (x - j (∑ i, d i)) * hπm m
    refine ⟨_, _, h6, ?_⟩
    apply hcs (g U * g t ^ n * (y - g (∑ i, d i)))
    have h7 := congrArg f h6
    rw [map_add, map_mul] at h7
    simp only [map_mul c, map_pow c, map_sub c, ← hcomm, hy, hpW]
    linear_combination f (j U) * f (j t) ^ n * h7
  have key2' : ∀ (k : ℕ) (x : E), (∃ y, c y = f x) → ∃ a : A, j t ^ k ∣ x - j a := by
    intro k
    induction k with
    | zero => intro x _; exact ⟨0, by simp⟩
    | succ k ih =>
      intro x hx
      obtain ⟨a, x', rfl, hx'⟩ := key2 x hx
      obtain ⟨a', w, hw⟩ := ih x' hx'
      refine ⟨a + t * a', w, ?_⟩
      rw [map_add, map_mul]
      linear_combination j t * hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact hsep x fun k => (htp k).trans (key1' _ x (by simp [hx]))
  · intro x hx
    by_contra hn
    obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits hn
    have htM : j t ∈ M := (Ideal.mem_sInf.mp htE) ⟨bot_le, hM⟩
    obtain ⟨a, m, z, h⟩ := hd x
    have haM : j a ∈ M := by
      have : j a = x * j π ^ m - j t * z := by linear_combination -h
      rw [this]
      exact M.sub_mem (M.mul_mem_right _ hxM) (M.mul_mem_right _ htM)
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one, ← map_one j, ← hsum, map_sum]
    refine M.sum_mem fun i _ => ?_
    rcases dich a i with ⟨b, hb⟩ | ⟨b, k, u, hu, hb⟩
    · exfalso
      apply hne' i
      have h3 := congrArg (fun x => f (j x)) hb
      simp only [map_mul] at h3
      have h4 := congrArg f h
      simp only [map_mul, map_add, map_pow] at h4
      rw [← (hx.mul ((hπ.map f).pow m)).dvd_mul_left]
      refine ⟨f (j b) + f (j (e i)) * f z, ?_⟩
      linear_combination h3 + f (j (e i)) * h4
    · have h3 := congrArg j hb
      simp only [map_mul, map_add, map_pow] at h3
      rw [← Ideal.unit_mul_mem_iff_mem M ((hπ.pow k).mul (hu.map j))]
      have : j π ^ k * j u * j (e i) = j (e i) * j a - j t * j b := by linear_combination -h3
      rw [this]
      exact M.sub_mem (M.mul_mem_left _ haM) (M.mul_mem_right _ htM)
  · intro x y hy
    have := (htp 1).trans (key1' _ x ⟨f (j U) * y, by rw [hy, hpW]; ring⟩)
    rwa [pow_one] at this
  · intro x hx
    have h1 : ∀ k, ∃ a : A, (p : E) ^ k ∣ x - j a := fun k =>
      (key2' ((n + 1) * k) x hx).imp fun a ha => (htp k).trans ha
    choose a ha using h1
    obtain ⟨L, hL⟩ := hA a (by
      intro k k' hk
      apply hsat
      rw [Ideal.mem_span_singleton, map_sub]
      have : j (a k) - j (a k') = (x - j (a k')) - (x - j (a k)) := by ring
      rw [this]
      exact dvd_sub ((pow_dvd_pow _ hk).trans (ha k')) (ha k))
    refine ⟨L, (sub_eq_zero.mp (hsep _ fun k => ?_)).symm⟩
    have h2 := map_dvd j (hL k)
    rw [map_pow, map_natCast, map_sub] at h2
    have : x - j L = (x - j (a k)) + (j (a k) - j L) := by ring
    rw [this]
    exact dvd_add (ha k) h2
end GlobalTheory.IoInj
