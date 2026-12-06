-- Prove2me | solution 1 for GlobalTheory.T.norm_dualExponential_le_of_ainf_valued
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:33:59.090112+00:00
-- url     : https://prove2.me/submissions/9f73b5c2-1814-4c44-9189-3f78881f339c

import Mathlib
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDualExponentialLeOfAinfValued
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_df.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDualExponentialLeOfAinfValuedStatement
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_BdRQuot_exists_t_pow
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_BdRQuot_mul_mem_zero
import Theorems.hex_ba.hex_d6.Thm_GlobalTheory_BdRQuot_pow_mem_Fil
import Theorems.hex_f7.hex_43.Thm_GlobalTheory_Cyc_ExpBound_act_mem
import Theorems.hex_ed.hex_21.Thm_GlobalTheory_Cyc_ExpBound_act_zeta
import Theorems.hex_ee.hex_ed.Thm_GlobalTheory_Cyc_ExpBound_graded
import Theorems.hex_77.hex_19.Thm_GlobalTheory_Cyc_ExpBound_iterate
import Theorems.hex_17.hex_a6.Thm_GlobalTheory_Cyc_ExpBound_logChi_coe
import Theorems.hex_79.hex_f5.Thm_GlobalTheory_Cyc_ExpBound_norm_zeta
import Theorems.hex_ae.hex_d2.Thm_GlobalTheory_Cyc_ExpBound_om_mem
import Theorems.hex_fb.hex_51.Thm_GlobalTheory_Cyc_ExpBound_q_mem
import Theorems.hex_8c.hex_51.Thm_GlobalTheory_Cyc_ExpBound_sum_val
import Theorems.hex_34.hex_f5.Thm_GlobalTheory_Cyc_ExpBound_t_mem
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_Cyc_ExpBound_theta_q
import Theorems.hex_ee.hex_14.Thm_GlobalTheory_Cyc_ExpBound_theta_sub
import Theorems.hex_dd.hex_05.Thm_GlobalTheory_Cyc_ExpBound_twistedCoboundary_t_pow_mul
import Theorems.hex_2f.hex_60.Thm_GlobalTheory_Cyc_ExpBound_zeta_mem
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
import Theorems.hex_fb.hex_6d.Thm_GlobalTheory_Cyc_TwistKill_act_algebraMap
import Theorems.hex_b4.hex_10.Thm_GlobalTheory_Cyc_TwistKill_act_inC
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_Cyc_TwistKill_continuous_algMap
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_54.hex_e3.Thm_GlobalTheory_PadicLogUnits_logZl_hom
import Theorems.hex_c5.hex_a6.Thm_GlobalTheory_T_cyclotomicTower_fixed_iff_mem_completedIntegers
import Theorems.hex_75.hex_bc.Thm_GlobalTheory_T_cyclotomic_tate_maximalIdeal_kills_first_cohomology
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_T_exists_cyclotomicTowerLevelGenerator_properties
import Theorems.hex_58.hex_66.Thm_GlobalTheory_T_exists_tate_operator_levelComplement
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_T_tate_decomposition_completed_cyclotomic_integers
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
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill GlobalTheory.BdRQuot
open scoped Formalism.Per
namespace GlobalTheory.Cyc.ExpBound
variable {l : ℕ} [Fact l.Prime]
theorem norm_le_of_log {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) {s : ℕ} (hs : Lev l s)
    (α : Om l) (hα : α ∈ Ks K s) (β : PadicComplex l)
    (h : ∀ σ ∈ Gj K s, ‖algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) *
      (α : PadicComplex l) + (act σ β - β)‖ ≤ 1) :
    ‖α‖ ≤ (l : ℝ) ^ (1 + s) := by
  obtain ⟨hn, hc, -⟩ := GlobalTheory.Cyc.cyc_basic l χ hχ
  obtain ⟨H1, H2⟩ := GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary l act χ ha hχ K s hs
  obtain ⟨_, ⟨α', hα', rfl⟩, hn', b, e⟩ := H1 (fun σ =>
    algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * (α : PadicComplex l) + (act σ β - β))
    ⟨(((continuous_algMap.comp ((GlobalTheory.PadicLogUnits.logZl_hom l).2.1.comp_continuous hc hn)).mul
      continuous_const).add ((GlobalTheory.Cyc.IsActC.continuous_orbit l act ha β).sub
        continuous_const)).continuousOn, h, fun g hg g' _ => by
        have h2 := act_algebraMap ha g (logZl l (χ g' : ℚ_[l]))
        have h3 := act_inC ha hg (y := (α : PadicComplex l)) ⟨α, hα, rfl⟩
        simp only [map_mul χ, Units.val_mul, (GlobalTheory.PadicLogUnits.logZl_hom l).1 _ _ (hn g) (hn g'),
          map_add, map_mul, map_sub, h2, h3, RingAut.mul_apply]
        ring⟩
  have h0 := H2 ((α - α' : Om l) : PadicComplex l) ⟨α - α', sub_mem hα hα', rfl⟩ (b - β)
    (fun σ hσ => by
      have := e σ hσ
      simp only [map_sub, UniformSpace.Completion.coe_sub] at this ⊢
      linear_combination this)
  rw [UniformSpace.Completion.coe_sub, sub_eq_zero] at h0
  rw [← PadicComplex.norm_extends, h0]
  exact hn'
end GlobalTheory.Cyc.ExpBound
end
end
section
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill GlobalTheory.BdRQuot
open scoped Formalism.Per
namespace GlobalTheory.Cyc.ExpBound
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
theorem norm_le_of_intMod (T : LocTied l P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s) (e : ℕ)
    (α : Om l) (hα : α ∈ Ks K s)
    (H : IntMod AI (Gj K s) e 0 (fun σ => algebraMap ℚ_[l] P.R.BdR (logZl l (P.χQ σ : ℚ_[l])) *
      (algebraMap (Om l) P.R.BdR α * P.ιB P.tB ^ e))) :
    ‖α‖ ≤ (l : ℝ) ^ (((e * (s + 1) + padicValNat l e.factorial + 1 + s : ℕ) : ℝ) +
      (e : ℝ) / ((l : ℝ) - 1)) := by
  set J := GlobalTheory.ThetaTie.thetaL T
  have hG := iterate T K hs (e := e) (fun σ => algebraMap ℚ_[l] P.R.BdR (logZl l (P.χQ σ : ℚ_[l])) *
    (algebraMap (Om l) P.R.BdR α * P.ιB P.tB ^ e))
    (fun σ => mul_mem_zero (q_mem _) (mul_mem_zero (om_mem _)
      (by simpa using pow_mem_Fil (t_mem (P := P)) e)))
    H e le_rfl
  have hsum : ∑ k ∈ Finset.range e, (1 + s + padicValInt l ((k : ℤ) - e)) =
      e * (s + 1) + padicValNat l e.factorial := by
    rw [Finset.sum_add_distrib, sum_val, Finset.sum_const, Finset.card_range, smul_eq_mul,
      add_comm 1 s]
  rw [hsum] at hG
  generalize e * (s + 1) + padicValNat l e.factorial = n at hG ⊢
  obtain ⟨c, hc, H2⟩ := hG
  obtain ⟨y, hy, rfl⟩ := exists_t_pow J 0 e c (by rwa [zero_add])
  have key := norm_le_of_log (act := AI.actC) ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K hs
    ((P.ζQ 1 - 1) ^ e * ((l : Om l) ^ n * α))
    (mul_mem (pow_mem (sub_mem (zeta_mem K hs.1) (one_mem _)) _)
      (mul_mem (pow_mem (natCast_mem _ l) _) hα))
    ((((AI.ζ 1 : OC l) : PadicComplex l) - 1) ^ e * J.θ y)
    (fun σ hσ => by
      obtain ⟨a, ha⟩ := H2 σ hσ
      have hm := mul_mem_zero (q_mem (P := P) (logZl l (P.χQ σ : ℚ_[l])))
        (om_mem ((l : Om l) ^ n * α))
      have hm2 := sub_mem (act_mem σ hy) hy
      have h2 := graded T J e (add_mem hm hm2) a (by
        rw [twistedCoboundary_t_pow_mul] at ha
        convert ha using 1
        simp only [sub_self, zpow_zero, Units.val_one, map_one, map_mul, map_pow, map_natCast]
        ring)
      rw [J.θ_add _ hm _ hm2, theta_sub J (act_mem σ hy) hy, J.θ_mul _ (q_mem _) _ (om_mem _),
        theta_q, J.θ_Om, J.θ_act _ _ hy] at h2
      rw [map_mul, map_pow, map_sub, map_one, act_zeta K hs.1 hσ]
      convert h2 using 2
      rw [AI.ζ_eq]
      have e1 : (((P.ζQ 1 - 1) ^ e * ((l : Om l) ^ n * α) : Om l) : PadicComplex l) =
          (((P.ζQ 1 : Om l) : PadicComplex l) - 1) ^ e *
            (((l : Om l) ^ n * α : Om l) : PadicComplex l) := by
        have e0 : ∀ x : Om l, (x : PadicComplex l) = algebraMap (Om l) (PadicComplex l) x :=
          fun _ => rfl
        rw [e0, e0, e0, map_mul, map_pow, map_sub, map_one]
      rw [e1]
      ring)
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hnl : ‖(l : Om l) ^ n‖ = (l : ℝ) ^ (-(n : ℝ)) := by
    rw [← map_natCast (algebraMap ℚ_[l] (Om l)), ← map_pow, PadicAlgCl.norm_extends,
      Padic.norm_p_pow, ← Real.rpow_intCast]
    simp
  rw [norm_mul, norm_mul, norm_pow, norm_zeta, hnl, ← Real.rpow_natCast, ← Real.rpow_mul hl.le,
    ← mul_assoc, ← Real.rpow_add hl, ← le_div_iff₀' (Real.rpow_pos_of_pos hl _),
    ← Real.rpow_natCast, ← Real.rpow_sub hl] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring
end GlobalTheory.Cyc.ExpBound
end
end
section
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill GlobalTheory.BdRQuot
open scoped Formalism.Per
namespace GlobalTheory.Cyc.ExpBound
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
theorem norm_expStar_le : ∀ (D : Formalism.BasicNotions.D7) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ e : ℕ, ∀ (z : GQ l → ℚ_[l]) (α : Om l), α ∈ Ks K s → ExpStar D.loc (Gj K s) e z α → (∃ b ∈ ((D.loc l).PD (botExt l)).Fil 0, ∀ σ ∈ Gj K s, ∃ a : Ainf l, algebraMap ℚ_[l] (D.loc l).R.BdR (z σ) - (algebraMap ℚ_[l] (D.loc l).R.BdR (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * (D.loc l).actQdR σ b - b) - (D.loc l).ιB ((D.locA l).ιA a) ∈ ((D.loc l).PD (botExt l)).Fil ((e : ℤ) + 1)) → ‖α‖ ≤ (l : ℝ) ^ (((e * (s + 1) + padicValNat l e.factorial + 1 + s : ℕ) : ℝ) + (e : ℝ) / ((l : ℝ) - 1)) := by
  rintro D l _ K s hs e z α hα ⟨-, b1, hb1, H1⟩ ⟨b, hb, H⟩
  simp only [logChi_coe] at H1
  refine norm_le_of_intMod (D.locT l) K hs e α hα ⟨b1 - b, sub_mem hb1 hb, fun σ hσ => ?_⟩
  obtain ⟨a, ha⟩ := H σ hσ
  refine ⟨a, ?_⟩
  convert sub_mem ha (H1 σ hσ) using 1
  simp only [cob, map_sub]
  ring
end GlobalTheory.Cyc.ExpBound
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
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ e : ℕ, ∀ (z : GQ l → ℚ_[l]) (α : Om l), α ∈ Ks K s → ExpStar D.loc (Gj K s) e z α → (∃ b ∈ ((D.loc l).PD (botExt l)).Fil 0, ∀ σ ∈ Gj K s, ∃ a : Ainf l, algebraMap ℚ_[l] (D.loc l).R.BdR (z σ) - (algebraMap ℚ_[l] (D.loc l).R.BdR (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * (D.loc l).actQdR σ b - b) - (D.loc l).ιB ((D.locA l).ιA a) ∈ ((D.loc l).PD (botExt l)).Fil ((e : ℤ) + 1)) → ‖α‖ ≤ (l : ℝ) ^ (((e * (s + 1) + padicValNat l e.factorial + 1 + s : ℕ) : ℝ) + (e : ℝ) / ((l : ℝ) - 1)) := by
  first | exact @GlobalTheory.Cyc.ExpBound.norm_expStar_le | exact GlobalTheory.Cyc.ExpBound.norm_expStar_le | (intros; apply GlobalTheory.Cyc.ExpBound.norm_expStar_le <;> assumption)
