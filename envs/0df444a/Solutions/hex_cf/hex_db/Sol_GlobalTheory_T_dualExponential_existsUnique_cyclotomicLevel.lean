-- Prove2me | solution 1 for GlobalTheory.T.dualExponential_existsUnique_cyclotomicLevel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:33:59.072136+00:00
-- url     : https://prove2.me/submissions/2d635442-d97e-4607-a8d1-f0162b131297

import Mathlib
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevelStatement
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_Cyc_IsActC_continuous_orbit
import Theorems.hex_e7.hex_46.Thm_GlobalTheory_Cyc_LogClass_act_algebraMap
import Theorems.hex_9e.hex_46.Thm_GlobalTheory_Cyc_LogClass_act_inC
import Theorems.hex_2b.hex_5a.Thm_GlobalTheory_Cyc_LogClass_conj_hinf
import Theorems.hex_0a.hex_63.Thm_GlobalTheory_Cyc_LogClass_continuous_logC
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_Cyc_LogClass_exists_scale
import Theorems.hex_1f.hex_83.Thm_GlobalTheory_Cyc_LogClass_exists_zeta
import Theorems.hex_45.hex_8f.Thm_GlobalTheory_Cyc_LogClass_gj_le
import Theorems.hex_1b.hex_7e.Thm_GlobalTheory_Cyc_LogClass_hinf_le_gj
import Theorems.hex_81.hex_8e.Thm_GlobalTheory_Cyc_LogClass_logC_hinf
import Theorems.hex_65.hex_bd.Thm_GlobalTheory_Cyc_LogClass_logC_mem
import Theorems.hex_30.hex_a0.Thm_GlobalTheory_Cyc_LogClass_logC_mul
import Theorems.hex_a4.hex_59.Thm_GlobalTheory_Cyc_LogClass_logC_ne_zero
import Theorems.hex_3b.hex_ce.Thm_GlobalTheory_Cyc_LogClass_mem_inC_iff
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_Cyc_LogClass_modify
import Theorems.hex_d5.hex_5b.Thm_GlobalTheory_Cyc_LogClass_norm_l_lt
import Theorems.hex_fb.hex_15.Thm_GlobalTheory_Cyc_LogClass_norm_l_pow
import Theorems.hex_50.hex_82.Thm_GlobalTheory_Cyc_LogClass_norm_logC
import Theorems.hex_e5.hex_ea.Thm_GlobalTheory_Cyc_LogClass_ohat_norm
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_Cyc_LogClass_vanish
import Theorems.hex_7a.hex_20.Thm_GlobalTheory_ExpDef_act_mem
import Theorems.hex_74.hex_cd.Thm_GlobalTheory_ExpDef_descend
import Theorems.hex_ae.hex_f2.Thm_GlobalTheory_ExpDef_exists_scale
import Theorems.hex_98.hex_e5.Thm_GlobalTheory_ExpDef_fl_anti
import Theorems.hex_6c.hex_63.Thm_GlobalTheory_ExpDef_fl_pow
import Theorems.hex_31.hex_2d.Thm_GlobalTheory_ExpDef_fl_succ
import Theorems.hex_ee.hex_90.Thm_GlobalTheory_ExpDef_graded
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_ExpDef_logChi_eq
import Theorems.hex_c3.hex_77.Thm_GlobalTheory_ExpDef_mul_mem_deRhamPeriodFiltration_of_mem_zero
import Theorems.hex_21.hex_a2.Thm_GlobalTheory_ExpDef_om_mem
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_ExpDef_q_mem
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_ExpDef_th_q
import Theorems.hex_d3.hex_9e.Thm_GlobalTheory_ExpDef_th_sub
import Theorems.hex_e3.hex_e0.Thm_GlobalTheory_ExpDef_th_tw
import Theorems.hex_a7.hex_91.Thm_GlobalTheory_ExpDef_tw_act
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_RingBasics_p_ne_zero
import Theorems.hex_c5.hex_a6.Thm_GlobalTheory_T_cyclotomicTower_fixed_iff_mem_completedIntegers
import Theorems.hex_75.hex_bc.Thm_GlobalTheory_T_cyclotomic_tate_maximalIdeal_kills_first_cohomology
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_T_exists_cyclotomicTowerLevelGenerator_properties
import Theorems.hex_58.hex_66.Thm_GlobalTheory_T_exists_tate_operator_levelComplement
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_T_nonempty_thetaOnBdRPlus_periodData
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_T_tate_decomposition_completed_cyclotomic_integers
import Theorems.hex_de.hex_01.Thm_GlobalTheory_T_tate_invariants_cyclotomic_twist
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.Cyc.LogClass
variable {l : ℕ} [Fact l.Prime]
theorem coeff_eq_zero {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (s : ℕ) (hs : Lev l s)
    (α : PadicComplex l) (hα : α ∈ inC (Ks K s)) (b : PadicComplex l)
    (hb : ∀ σ ∈ Gj K s, logC χ σ * α = act σ b - b) : α = 0 := by
  have hl0 : (l : PadicComplex l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨⟨γ, hγ⟩, -⟩ := GlobalTheory.T.exists_cyclotomicTowerLevelGenerator_properties l act χ ha hχ K s hs
  obtain ⟨T1a, T1b, -, -, T1e, -⟩ := GlobalTheory.T.tate_decomposition_completed_cyclotomic_integers l act χ ha hχ K s hs.1
  obtain ⟨n, hn⟩ := exists_scale b
  have hO : (l : PadicComplex l) ^ n * b ∈ Ohat K := by
    refine (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ hn).1 fun h hh => ?_
    have := hb h (hinf_le_gj K s hh)
    rw [logC_hinf hχ K hh, zero_mul, eq_comm, sub_eq_zero] at this
    rw [map_mul, map_pow, map_natCast, this]
  obtain ⟨y, hy, x, hx, hyx⟩ := T1a _ hO
  have h1 := congrArg (act γ) hyx
  rw [map_mul, map_pow, map_natCast, map_add, act_inC ha hγ.1 hy.1] at h1
  have h2 : logC χ γ * α = 0 := by
    refine T1b _ ?_ _ ((Xj K s).sub_mem (T1e γ (gj_le K s hγ.1) x hx) hx) n ?_
    · rw [mem_inC_iff]
      exact Subfield.mul_mem _ (logC_mem χ _ γ) hα
    · rw [hb γ hγ.1]
      linear_combination h1 - hyx
  exact (mul_eq_zero.1 h2).resolve_left (logC_ne_zero hs hγ)
end GlobalTheory.Cyc.LogClass
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.Cyc.LogClass
variable {l : ℕ} [Fact l.Prime]
theorem exists_coeff {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (s : ℕ) (hs : Lev l s)
    (c : GQ l → PadicComplex l) (hc : CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1} c) :
    ∃ α ∈ inC (Ks K s), ‖α‖ ≤ (l : ℝ) ^ (1 + s) ∧ ∃ b : PadicComplex l,
      ∀ σ ∈ Gj K s, c σ = logC χ σ * α + (act σ b - b) := by
  have hp : l.Prime := Fact.out
  have hle := hinf_le_gj K s
  have hl0 : (l : PadicComplex l) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlR : (0 : ℝ) < l := by exact_mod_cast hp.pos
  obtain ⟨x, hx, hx2⟩ := GlobalTheory.T.cyclotomic_tate_maximalIdeal_kills_first_cohomology l act ha K 1 (l : PadicComplex l)
    ⟨l, natCast_mem (Kinf K) l, by simp⟩ norm_l_lt (fun g _ => c g)
    ⟨continuousOn_pi.2 fun _ => hc.1.mono hle, fun g hg _ => hc.2.1 g (hle hg),
      fun g hg h hh => by
        funext k
        exact hc.2.2 g (hle hg) h (hle hh)⟩
  have hx3 : ∀ h ∈ Hinf K, (l : PadicComplex l) * c h = act h (x 0) - x 0 := fun h hh => by
    simpa using congrFun (hx2 h hh) 0
  have hc1 : CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1}
      (fun g => (l : PadicComplex l) * c g - (act g (x 0) - x 0)) := by
    have := modify ha hχ (Gj K s) 0 1 c (by simpa [chiC] using hc) (x 0) (hx 0)
    simpa [chiC] using this
  set c1 : GQ l → PadicComplex l :=
    fun g => (l : PadicComplex l) * c g - (act g (x 0) - x 0) with hc1def
  have hc1H : ∀ h ∈ Hinf K, c1 h = 0 := fun h hh => by
    simp only [hc1def, hx3 h hh, sub_self]
  obtain ⟨⟨γ, hγ⟩, hgen⟩ := GlobalTheory.T.exists_cyclotomicTowerLevelGenerator_properties l act χ ha hχ K s hs
  have hO : c1 γ ∈ Ohat K := by
    refine (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ (hc1.2.1 γ hγ.1)).1 fun h hh => ?_
    have hconj := conj_hinf hχ K s hγ.1 hh
    have e1 := hc1.2.2 h (hle hh) γ hγ.1
    have e2 := hc1.2.2 γ hγ.1 _ (hle hconj)
    have e3 : γ * (γ⁻¹ * h * γ) = h * γ := by group
    rw [e3, e1, hc1H h hh, hc1H _ hconj] at e2
    simpa using e2
  obtain ⟨T1a, -, T1c, -⟩ := GlobalTheory.T.tate_decomposition_completed_cyclotomic_integers l act χ ha hχ K s hs.1
  obtain ⟨y, hy, w, hw, hyw⟩ := T1a _ hO
  obtain ⟨ζ, hζ, hζK, -⟩ := exists_zeta K s hs.1
  have hζ0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.one_lt)
  obtain ⟨S, hS, -⟩ := GlobalTheory.T.exists_tate_operator_levelComplement l act χ ha hχ K s hs γ hγ ζ hζ
  obtain ⟨hv, hv2, -⟩ := hS w hw
  have hvO := T1c _ hv
  have hz : ∀ g ∈ Gj K s, act g (S w / (ζ - 1)) = act g (S w) / (ζ - 1) := fun g hg => by
    rw [map_div₀, map_sub, map_one, act_inC ha hg hζK]
  have hL0 := logC_ne_zero hs hγ
  have hβ : y / logC χ γ ∈ inC (Ks K s) := by
    rw [mem_inC_iff]
    exact Subfield.div_mem _ hy.1 (logC_mem χ _ γ)
  have key := vanish (Gj K s) (Hinf K) hle (fun g y => act g y) (fun g => by simp)
    (fun g => c1 g - logC χ g * (y / logC χ γ) - (act g (S w / (ζ - 1)) - S w / (ζ - 1)))
    ((hc1.1.sub ((continuous_logC hχ).mul continuous_const).continuousOn).sub
      ((GlobalTheory.Cyc.IsActC.continuous_orbit l act ha _).sub continuous_const).continuousOn)
    (fun g hg h hh => by
      have h1 := hc1.2.2 g hg h hh
      have h2 : act g (logC χ h) = logC χ h := act_algebraMap ha g _
      have h3 := act_inC ha hg hβ
      generalize S w / (ζ - 1) = z
      generalize y / logC χ γ = β at h3 ⊢
      clear_value c1
      simp only [h1, logC_mul hχ, map_sub, map_mul, h2, h3, RingAut.mul_apply]
      ring)
    γ hγ.1 (hgen γ hγ).2.2
    (fun h hh => by
      rw [hc1H h hh, logC_hinf hχ K hh, hz h (hle hh),
        (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ (ohat_norm K hvO)).2 hvO h hh]
      ring)
    (by
      rw [hz γ hγ.1, ← sub_div, hv2, hyw, mul_div_cancel₀ _ hL0, mul_div_cancel_left₀ _ hζ0]
      ring)
  refine ⟨y / logC χ γ / l, ?_, ?_, (x 0 + S w / (ζ - 1)) / l, fun σ hσ => ?_⟩
  · rw [mem_inC_iff]
    exact Subfield.div_mem _ hβ (natCast_mem _ l)
  · have h1 := norm_l_pow (l := l) 1
    rw [pow_one] at h1
    rw [norm_div, norm_div, norm_logC hs hγ, h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      div_inv_eq_mul, div_inv_eq_mul, mul_assoc, ← pow_add, add_comm s 1]
    exact mul_le_of_le_one_left (by positivity) hy.2
  · have := key σ hσ
    simp only [hc1def] at this
    rw [map_div₀ (act σ) _ (l : PadicComplex l), map_natCast, map_add]
    generalize S w / (ζ - 1) = z at this ⊢
    generalize y / logC χ γ = β at this ⊢
    field_simp
    linear_combination this
end GlobalTheory.Cyc.LogClass
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.Cyc.LogClass
variable {l : ℕ} [Fact l.Prime]
theorem image_H1_logChi : ∀ (l : ℕ) [Fact l.Prime] (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ), IsActC act → IsCyc χ → ∀ (K : FinExt l), ∀ s : ℕ, Lev l s → (∀ c : GQ l → PadicComplex l, CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1} c → ∃ α ∈ inC (Ks K s), ‖α‖ ≤ (l : ℝ) ^ (1 + s) ∧ ∃ b : PadicComplex l, ∀ σ ∈ Gj K s, c σ = algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α + (act σ b - b)) ∧ ∀ α ∈ inC (Ks K s), ∀ b : PadicComplex l, (∀ σ ∈ Gj K s, algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α = act σ b - b) → α = 0 :=
  fun _ _ _ _ ha hχ K s hs =>
    ⟨fun c hc => exists_coeff ha hχ K s hs c hc, fun α hα b hb => coeff_eq_zero ha hχ K s hs α hα b hb⟩
end GlobalTheory.Cyc.LogClass
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary : ∀ (l : ℕ) [Fact l.Prime] (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ), IsActC act → IsCyc χ → ∀ (K : FinExt l), ∀ s : ℕ, Lev l s → (∀ c : GQ l → PadicComplex l, CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1} c → ∃ α ∈ inC (Ks K s), ‖α‖ ≤ (l : ℝ) ^ (1 + s) ∧ ∃ b : PadicComplex l, ∀ σ ∈ Gj K s, c σ = algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α + (act σ b - b)) ∧ ∀ α ∈ inC (Ks K s), ∀ b : PadicComplex l, (∀ σ ∈ Gj K s, algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α = act σ b - b) → α = 0 := by
  first | exact @GlobalTheory.Cyc.LogClass.image_H1_logChi | exact GlobalTheory.Cyc.LogClass.image_H1_logChi | (intros; apply GlobalTheory.Cyc.LogClass.image_H1_logChi <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
section Main
variable {AI : LocAinf l P} (T : LocTied l P AI) (J : ThetaL P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s)
include J hs
theorem eq_zero_of_cob {e : ℕ} {α : Om l} (hα : α ∈ Ks K s) {b : P.R.BdR} (hb : b ∈ Fl P 0)
    (h : ∀ σ ∈ Gj K s, qB P (logZl l (P.χQ σ)) * (algebraMap (Om l) P.R.BdR α * tt P ^ e) -
        (cB P (-(e : ℤ)) σ * P.actQdR σ b - b) ∈ Fl P ((e : ℤ) + 1)) : α = 0 := by
  have h3 := fun σ => mul_mem_deRhamPeriodFiltration_of_mem_zero (q_mem (logZl l (P.χQ σ))) (om_mem (P := P) α)
  have key : ∀ i : ℕ, i ≤ e → ∃ y ∈ Fl P 0, b = tt P ^ i * y := by
    intro i hi
    induction i with
    | zero => exact ⟨b, hb, by simp⟩
    | succ i ih =>
      obtain ⟨y, hy, rfl⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ : ∃ d, e = i + 1 + d := Nat.exists_eq_add_of_le hi
      have h0 : J.θ y = 0 := by
        refine (GlobalTheory.T.tate_invariants_cyclotomic_twist l AI.actC P.χQ ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K s hs
          ((i : ℤ) - (i + 1 + d : ℕ)) _ fun σ hσ => ?_).1 (by omega)
        have h1 := mul_mem_deRhamPeriodFiltration_of_mem_zero (q_mem ((P.χQ σ ^ ((i : ℤ) - (i + 1 + d : ℕ)) : ℚ_[l]ˣ) : ℚ_[l])) (act_mem σ hy)
        rw [← th_tw J _ _ hy, ← sub_eq_zero, ← th_sub J h1 hy, ← fl_succ J i (sub_mem h1 hy)]
        have h4 := (fl_pow J 0 (i + 1 + d) _).2 ⟨_, h3 σ, rfl⟩
        have h5 := sub_mem (fl_anti (a := i + 1) d (by simpa using h4))
          (fl_anti (a := i + 1) (d + 1) (by convert h σ hσ using 2; push_cast; ring))
        convert h5 using 1
        rw [mul_sub, ← tw_act]
        ring
      have := (fl_succ J i hy).2 h0
      exact (fl_pow J 0 (i + 1) _).1 (by simpa using this)
  obtain ⟨y, hy, rfl⟩ := key e le_rfl
  have := (GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary l AI.actC P.χQ ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K s hs).2 α ⟨α, hα, rfl⟩
    (J.θ y) fun σ hσ => by
      have h1 := act_mem σ hy
      rw [← J.θ_Om, ← th_q J _ (om_mem α), ← J.θ_act σ y hy, ← th_sub J h1 hy, ← sub_eq_zero,
        ← th_sub J (h3 σ) (sub_mem h1 hy), ← fl_succ J e (sub_mem (h3 σ) (sub_mem h1 hy))]
      convert h σ hσ using 1
      rw [tw_act, sub_self]
      simp only [cB, zpow_zero, Units.val_one, map_one]
      ring
  exact (algebraMap (Om l) (PadicComplex l)).injective (this.trans (map_zero _).symm)
end Main
end GlobalTheory.ExpDef
end
end
section
noncomputable section
namespace GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
section Coh
variable {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
  (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) {s : ℕ} (hs : Lev l s)
include ha hχ hs
theorem H1_spanned_by_log_cyclotomic {f : GQ l → PadicComplex l} (hf : CocOn (Gj K s) (fun g y => act g y) Set.univ f) :
    ∃ α ∈ Ks K s, ∃ b, ∀ g ∈ Gj K s,
      f g = qC l (logZl l (χ g : ℚ_[l])) * ((α : Om l) : PadicComplex l) + (act g b - b) := by
  obtain ⟨m, hm⟩ := exists_scale K s hf.1
  obtain ⟨_, ⟨α, hα, rfl⟩, -, x, hx⟩ := (GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary l act χ ha hχ K s hs).1
    (fun g => (l : PadicComplex l) ^ m * f g)
    ⟨continuousOn_const.mul hf.1, hm, fun g hg h hh => by
      simp only [hf.2.2 g hg h hh, map_mul, map_pow, map_natCast]; ring⟩
  have hl : (l : PadicComplex l) ^ m ≠ 0 := pow_ne_zero _ GlobalTheory.RingBasics.p_ne_zero
  refine ⟨α / l ^ m, div_mem hα (pow_mem (natCast_mem _ _) _), x / l ^ m, fun g hg => ?_⟩
  have := hx g hg
  have e : ((α / l ^ m : Om l) : PadicComplex l) = (α : PadicComplex l) / l ^ m := by
    change algebraMap (Om l) (PadicComplex l) (α / l ^ m) = algebraMap (Om l) (PadicComplex l) _ / _
    rw [map_div₀, map_pow, map_natCast (algebraMap (Om l) (PadicComplex l))]
  simp only [map_div₀, map_pow, map_natCast, e] at this ⊢
  rw [← mul_div_assoc, ← sub_div, ← add_div, ← this, mul_div_cancel_left₀ _ hl]
end Coh
end GlobalTheory.ExpDef
end
end
section
noncomputable section
namespace GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
section Main
variable {AI : LocAinf l P} (T : LocTied l P AI) (J : ThetaL P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s)
include T J hs
theorem exists_exp {e : ℕ} {z : GQ l → ℚ_[l]}
    (hz : CocOn (Gj K s) (fun σ y => ((P.χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z) :
    ∃ α ∈ Ks K s, ∃ b ∈ Fl P 0, ∀ σ ∈ Gj K s,
      qB P (z σ) - qB P (logZl l (P.χQ σ)) * (algebraMap (Om l) P.R.BdR α * tt P ^ e) -
        (cB P (-(e : ℤ)) σ * P.actQdR σ b - b) ∈ Fl P ((e : ℤ) + 1) := by
  obtain ⟨b, hb, h⟩ := descend T J K hs hz e le_rfl
  obtain ⟨y, hy, hc⟩ := graded T J K hz e hb h
  obtain ⟨α, hα, β, hβ⟩ := H1_spanned_by_log_cyclotomic ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K hs (by simpa [chiC] using hc)
  obtain ⟨x, hx, rfl⟩ := J.θ_onto β
  refine ⟨α, hα, b + tt P ^ e * x, add_mem hb (fl_anti e ((fl_pow J 0 e _).2 ⟨x, hx, rfl⟩)),
    fun σ hσ => ?_⟩
  have h1 := act_mem σ hx
  have h3 := mul_mem_deRhamPeriodFiltration_of_mem_zero (q_mem (logZl l (P.χQ σ))) (om_mem (P := P) α)
  have h2 := (fl_succ J e (sub_mem (sub_mem (hy σ hσ).1 h3) (sub_mem h1 hx))).2 (by
    rw [th_sub J (sub_mem (hy σ hσ).1 h3) (sub_mem h1 hx), th_sub J h1 hx, th_sub J (hy σ hσ).1 h3,
      th_q J _ (om_mem α), J.θ_Om, J.θ_act σ x hx, hβ σ hσ]
    ring)
  convert h2 using 1
  rw [map_add, mul_add, tw_act, mul_sub, mul_sub, ← (hy σ hσ).2, sub_self]
  simp only [cB, zpow_zero, Units.val_one, map_one]
  ring
end Main
end GlobalTheory.ExpDef
end
end
section
noncomputable section
namespace GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem expStar_existsUnique : ∀ (D : Formalism.BasicNotions.D7) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ e : ℕ, (∀ z : GQ l → ℚ_[l], CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z → ∃ α ∈ Ks K s, ExpStar D.loc (Gj K s) e z α) ∧ ∀ (z : GQ l → ℚ_[l]) (α α' : Om l), α ∈ Ks K s → α' ∈ Ks K s → ExpStar D.loc (Gj K s) e z α → ExpStar D.loc (Gj K s) e z α' → α = α' := by
  intro D l _ K s hs e
  obtain ⟨J⟩ := GlobalTheory.T.nonempty_thetaOnBdRPlus_periodData D l
  constructor
  · intro z hz
    obtain ⟨α, hα, b, hb, h⟩ := exists_exp (D.locT l) J K hs hz
    exact ⟨α, hα, hz, b, hb, fun σ hσ => by rw [logChi_eq]; exact h σ hσ⟩
  · rintro z α α' hα hα' ⟨-, b, hb, h⟩ ⟨-, b', hb', h'⟩
    refine sub_eq_zero.1 (eq_zero_of_cob (e := e) J K hs (sub_mem hα hα') (sub_mem hb' hb) fun σ hσ => ?_)
    convert sub_mem (h' σ hσ) (h σ hσ) using 1
    simp only [logChi_eq, map_sub, cB, qB, tt]
    ring
end GlobalTheory.ExpDef
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ e : ℕ, (∀ z : GQ l → ℚ_[l], CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z → ∃ α ∈ Ks K s, ExpStar D.loc (Gj K s) e z α) ∧ ∀ (z : GQ l → ℚ_[l]) (α α' : Om l), α ∈ Ks K s → α' ∈ Ks K s → ExpStar D.loc (Gj K s) e z α → ExpStar D.loc (Gj K s) e z α' → α = α' := by
  first | exact @GlobalTheory.ExpDef.expStar_existsUnique | exact GlobalTheory.ExpDef.expStar_existsUnique | (intros; apply GlobalTheory.ExpDef.expStar_existsUnique <;> assumption)
