-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.coord_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:10:06.426229+00:00
-- url     : https://prove2.me/submissions/a2545176-5cb8-4c0d-a9dd-c49d5f56f501

import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_closed
import Theorems.hex_b2.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_compact
import Theorems.hex_21.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_coord_ne_of_det
import Theorems.hex_64.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_contDiff
import Theorems.hex_f6.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_norm_le
import Theorems.hex_5b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_compact
import Theorems.hex_e4.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_levi
import Theorems.hex_4a.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_smooth
import Theorems.hex_9b.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ext_glue
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_cd.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hormander_open
import Theorems.hex_d6.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_isOpen_punct
import Theorems.hex_bb.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_iso_zero
import Theorems.hex_da.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_levi_unif
import Theorems.hex_75.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_norm_pair_sq_le
import Theorems.hex_80.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_continuousOn
import Theorems.hex_7c.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_nonneg
import Theorems.hex_94.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_pos
import Theorems.hex_f4.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_sq_le_two
import Theorems.hex_38.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_bdd
import Theorems.hex_f1.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_zero
import Theorems.hex_c3.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_levi
import Theorems.hex_c6.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_smooth
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_09.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_comp_cpt_diffOn
import Theorems.hex_62.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_coord_data
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_cd.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_compact
import Theorems.hex_5b.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_levi
import Theorems.hex_91.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_nonneg
import Theorems.hex_f8.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_smooth
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_27.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_psie_cdAt
import Theorems.hex_3c.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_psie_levi
import Theorems.hex_f2.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_sig_cpt_diffAt
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
theorem interp_euclid (hU : IsOpen U) (e : V n → ℝ) (he : ContDiffOn ℝ ∞ e U)
    (hel : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (e w : ℂ)) y ξ).re)
    (hec : ∀ a, IsCompact {y | y ∈ U ∧ e y ≤ a}) (he0 : ∀ y ∈ U, 0 ≤ e y)
    (s : Fin n → V n → ℂ) (hs : ∀ k, DifferentiableOn ℂ (s k) U) (k0 : Fin n)
    (hgn : ∀ W : Set (V n), IsOpen W → W ⊆ U → W.Nonempty → ∃ y ∈ W, s k0 y ≠ 0)
    (ψ : V n → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hψl : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (ψ w : ℂ)) y ξ).re)
    (ε : ℝ) (hε : 0 < ε) (hball : closedBall (0 : V n) (2 * ε) ⊆ U)
    (hiso : ∀ y ∈ closedBall (0 : V n) (2 * ε), (∀ k, s k y = 0) → y = 0)
    (c : ℝ) (hc : 0 < c)
    (hpos : ∀ y ∈ closedBall (0 : V n) (2 * ε), ∀ ξ : Fin n → ℂ,
      c * ∑ j, ‖ξ j‖ ^ 2 ≤ (leviV n (fun w => (ψ w : ℂ)) y ξ).re) :
    ∃ F : V n → ℂ, DifferentiableOn ℂ F U ∧
      ∫⁻ y in U, ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) *
        nsq s y ^ (-(n : ℝ))) < ⊤ := by
  set U' := {y | y ∈ U ∧ s k0 y ≠ 0} with hU'def
  have hU' : IsOpen U' := isOpen_punct hU (hs k0)
  obtain ⟨M, hM0, hM⟩ := wdb_cut_bdd (n := n) ε hε
  have hannpos : ∀ y ∈ ann (n := n) ε, 0 < nsq s y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0; have h1 := hy.1; rw [h0, norm_zero] at h1; linarith
    by_contra hle
    have h0 : nsq s y = 0 := le_antisymm (not_lt.1 hle) (nsq_nonneg s y)
    apply hy0
    refine hiso y (by simpa using hy.2) fun k => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (s k y))).1 h0 k
      (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this
  have hannU : ann (n := n) ε ⊆ U := fun y hy => hball (by simpa using hy.2)
  have hexpc : ContinuousOn (fun y => Real.exp (-wgt ψ s y)) (ann (n := n) ε) := by
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
    exact (hψ.continuousOn.mono hannU).add (continuousOn_const.mul
      (((nsq_continuousOn hU hs).mono hannU).log fun y hy => (hannpos y hy).ne'))
  obtain ⟨B, hB⟩ := (ann_compact (n := n) ε).exists_bound_of_continuousOn hexpc
  set h : V n → ENNReal := (ann (n := n) ε).indicator fun _ => ENNReal.ofReal (M / c) with hdef
  have hhm : Measurable h := measurable_const.indicator (ann_closed ε).measurableSet
  have hb : ∀ y ∈ U', ∀ ξ : Fin n → ℂ,
      ENNReal.ofReal (‖∑ j, wdb n j (cut ε hε) y * (starRingEnd ℂ) (ξ j)‖ ^ 2) ≤
        h y * ENNReal.ofReal (leviV n (fun w => (wgt ψ s w : ℂ)) y ξ).re := by
    intro y hy ξ
    by_cases hya : y ∈ ann (n := n) ε
    · have hl := wgt_levi hU hψ hs k0 hy.1 hy.2 ξ
      have hp := hpos y (by simpa using hya.2) ξ
      have hcs := norm_pair_sq_le (fun j => wdb n j (cut ε hε) y) ξ
      have hMy := hM y
      rw [hdef, Set.indicator_of_mem hya, ← ENNReal.ofReal_mul (div_nonneg hM0 hc.le)]
      apply ENNReal.ofReal_le_ofReal
      have hξ : 0 ≤ ∑ j, ‖ξ j‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
      calc ‖∑ j, wdb n j (cut ε hε) y * (starRingEnd ℂ) (ξ j)‖ ^ 2
          ≤ (∑ j, ‖wdb n j (cut ε hε) y‖ ^ 2) * ∑ j, ‖ξ j‖ ^ 2 := hcs
        _ ≤ M * ∑ j, ‖ξ j‖ ^ 2 := mul_le_mul_of_nonneg_right hMy hξ
        _ = M / c * (c * ∑ j, ‖ξ j‖ ^ 2) := by field_simp
        _ ≤ M / c * (leviV n (fun w => (wgt ψ s w : ℂ)) y ξ).re :=
            mul_le_mul_of_nonneg_left (hp.trans hl) (div_nonneg hM0 hc.le)
    · have hz : ∀ j, wdb n j (cut ε hε) y = 0 := by
        intro j
        apply wdb_cut_zero
        simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hya
        exact hya
      simp [hz]
  obtain ⟨G, hGd, hest⟩ := hormander_open hU' (epunct e (s k0)) (epunct_smooth hU he (hs k0))
    (epunct_levi hU he hel (hs k0)) (epunct_compact hU he hec he0 (hs k0))
    (wgt ψ s) (wgt_smooth hU hψ hs k0)
    (fun y hy ξ => (hψl y hy.1 ξ).trans (wgt_levi hU hψ hs k0 hy.1 hy.2 ξ))
    (cut ε hε) (cut_contDiff ε hε).contDiffOn h hhm hb
  have hRHS : ∫⁻ y in U', h y * ENNReal.ofReal (Real.exp (-wgt ψ s y)) < ⊤ := by
    calc ∫⁻ y in U', h y * ENNReal.ofReal (Real.exp (-wgt ψ s y))
        ≤ ∫⁻ y, (ann (n := n) ε).indicator
            (fun _ => ENNReal.ofReal (M / c) * ENNReal.ofReal B) y := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
          by_cases hya : y ∈ ann (n := n) ε
          · rw [hdef, Set.indicator_of_mem hya, Set.indicator_of_mem hya]
            have := hB y hya
            rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal this) zero_le
          · rw [hdef, Set.indicator_of_notMem hya, Set.indicator_of_notMem hya, zero_mul]
      _ = ENNReal.ofReal (M / c) * ENNReal.ofReal B * volume (ann (n := n) ε) :=
          lintegral_indicator_const (ann_closed ε).measurableSet _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (ann_compact ε).measure_lt_top
  have hL : ∀ p ∈ U, ∃ ρ > 0, ball p ρ ⊆ U ∧
      ∫⁻ y in ball p ρ \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2) < ⊤ := by
    intro p hp
    obtain ⟨ρ', hρ', hsub'⟩ := Metric.isOpen_iff.1 hU p hp
    have hcb : closedBall p (ρ' / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub'
    refine ⟨ρ' / 2, by positivity, ball_subset_closedBall.trans hcb, ?_⟩
    have hKc : ContinuousOn (fun y => Real.exp (ψ y) * nsq s y ^ n) (closedBall p (ρ' / 2)) :=
      ((Real.continuous_exp.comp_continuousOn hψ.continuousOn).mul
        ((nsq_continuousOn hU hs).pow n)).mono hcb
    obtain ⟨K, hK⟩ := (isCompact_closedBall p (ρ' / 2)).exists_bound_of_continuousOn hKc
    have hSm : MeasurableSet (ball p (ρ' / 2) \ {y | s k0 y = 0}) := by
      have := ((hs k0).continuousOn.mono (ball_subset_closedBall.trans hcb)).isOpen_inter_preimage
        isOpen_ball (isOpen_compl_singleton (x := (0 : ℂ)))
      exact this.measurableSet
    have hSU : ball p (ρ' / 2) \ {y | s k0 y = 0} ⊆ U' :=
      fun y hy => ⟨hcb (ball_subset_closedBall hy.1), hy.2⟩
    have hpt : ∀ y ∈ ball p (ρ' / 2) \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2) ≤
        ENNReal.ofReal 2 + ENNReal.ofReal (2 * |K|) *
          ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
      intro y hy
      have hNp := nsq_pos (hSU hy).2
      have hKy := hK y (ball_subset_closedBall hy.1)
      have hew : Real.exp (wgt ψ s y) = Real.exp (ψ y) * nsq s y ^ n := by
        rw [wgt, Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hNp, mul_comm (Real.log _)]
      have hK' : Real.exp (wgt ψ s y) ≤ |K| := by
        rw [hew]; exact (le_abs_self _).trans (by rw [Real.norm_eq_abs] at hKy; exact hKy.trans (le_abs_self K))
      have hA := sq_le_two (cut ε hε y) (G y)
      have hc1 := cut_norm_le ε hε y
      set A := ‖cut ε hε y - G y‖ ^ 2
      have hAe : 0 ≤ A * Real.exp (-wgt ψ s y) := by positivity
      have hprod : A * Real.exp (-wgt ψ s y) * Real.exp (wgt ψ s y) = A := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h2 : A ≤ |K| * (A * Real.exp (-wgt ψ s y)) := by
        have := mul_le_mul_of_nonneg_left hK' hAe
        rw [hprod] at this; linarith
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hc2 : ‖cut ε hε y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (cut ε hε y)]
      nlinarith
    calc ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2)
        ≤ ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0}, (ENNReal.ofReal 2 + ENNReal.ofReal (2 * |K|) *
            ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y))) :=
          setLIntegral_mono' hSm hpt
      _ = ENNReal.ofReal 2 * volume (ball p (ρ' / 2) \ {y | s k0 y = 0}) +
            ENNReal.ofReal (2 * |K|) * ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0},
              ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((measure_mono Set.diff_subset).trans_lt measure_ball_lt_top), ENNReal.mul_lt_top
            ENNReal.ofReal_lt_top ?_⟩
          exact ((lintegral_mono_set hSU).trans hest).trans_lt hRHS
  obtain ⟨F, hFd, hFeq⟩ := ext_glue hU (s k0) G (hs k0) hgn hGd hL
  refine ⟨F, hFd, ?_⟩
  have hnull := zeros_null hU (hs k0) hgn
  have hUsplit : U ⊆ U' ∪ {y | y ∈ U ∧ s k0 y = 0} := fun y hy => by
    by_cases h0 : s k0 y = 0
    · exact Or.inr ⟨hy, h0⟩
    · exact Or.inl ⟨hy, h0⟩
  calc ∫⁻ y in U, ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ)))
      ≤ ∫⁻ y in U' ∪ {y | y ∈ U ∧ s k0 y = 0},
          ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ))) :=
        lintegral_mono_set hUsplit
    _ ≤ (∫⁻ y in U', ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) *
            nsq s y ^ (-(n : ℝ)))) + ∫⁻ y in {y | y ∈ U ∧ s k0 y = 0},
            ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ))) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ y in U', ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
        refine setLIntegral_congr_fun hU'.measurableSet (fun y hy => ?_)
        rw [hFeq hy, Real.rpow_def_of_pos (nsq_pos hy.2), mul_assoc, ← Real.exp_add]
        congr 3
        simp only [wgt]
        ring
    _ ≤ _ := hest
    _ < ⊤ := hRHS
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
theorem solution (hLU : LUStatement (E := E)) (hC : OmFConnStatement (E := E)) (Xa : ArchInM X)
    (Fl : FlatM X Xa) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r) (ho : IsOrth X x0)
    (hψs : ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0)) (bb m : ℝ) (hbb : 0 < bb) (hbm : bb < m)
    (hmar : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      m * leviRh X x0 z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ)
    (η : ℝ) (hη : 0 < η)
    (hstr : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      2 * η * leviO X x0 (phla X Xa.L) z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ)
    (hLnn : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, 0 ≤ leviO X x0 (phla X Xa.L) z ξ)
    (j : Fin Fl.δ) (b0 : Frame X.Ψ r) (hb0 : b0 ∈ Bor X.Ψ r) (hx : Fl.xs j = rmul x0 b0) :
    ∃ (ε : ℝ) (hε : 0 < ε), closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0 ∧
      (∀ y ∈ closedBall (0 : V (nd X)) (2 * ε), (∀ k, Fl.s k (cpt X x0 y) = 0) → y = 0) ∧
      volume {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} = 0 ∧
      ∃ F : V (nd X) → ℂ, DifferentiableOn ℂ F (OmF X x0) ∧
        ∫⁻ y in OmF X x0, ENNReal.ofReal (‖HE.cut ε hε y - F y‖ ^ 2 *
          Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb y) *
          HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y ^ (-(nd X : ℝ))) < ⊤ := by
  obtain ⟨hw, hs0, hdet⟩ := coord_data X hLU Xa Fl j x0 ho b0 hb0 hx
  have hw0 : X.IsSec Xa.L Fl.w0 := Fl.weightForm_vanishes.1.1.1
  have hs : ∀ k, X.IsSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1.1
  have hx0 := orth_mem_dom X x0 ho
  have hO := ExF.isOpen_OmF X x0
  have h00 := zero_mem_OmF X x0 ho
  have hσd : DifferentiableAt ℂ (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0 :=
    sig_cpt_diffAt X hw0 hs (by rw [cpt_zero]; exact hx0) (by rw [cpt_zero]; exact hw)
  have hσ0 : (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0 = 0 := by
    show WithLp.toLp 2 (fun k => Fl.s k (cpt X x0 0) / Fl.w0 (cpt X x0 0)) = 0
    simp only [cpt_zero, hs0, zero_div]
    rfl
  obtain ⟨δ, hδ, hiso0⟩ := HE.iso_zero hσd.hasFDerivAt hdet hσ0
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hO 0 h00
  have hε : 0 < min (δ / 2) (ρ / 4) := lt_min (by positivity) (by positivity)
  have hε1 := min_le_left (δ / 2) (ρ / 4)
  have hε2 := min_le_right (δ / 2) (ρ / 4)
  have hball : closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)) ⊆ OmF X x0 := fun y hy =>
    hρU (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)))
  have hiso : ∀ y ∈ closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)),
      (∀ k, Fl.s k (cpt X x0 y) = 0) → y = 0 := by
    intro y hy hsy
    refine hiso0 y (mem_closedBall.2 ((mem_closedBall.1 hy).trans (by linarith))) ?_
    show WithLp.toLp 2 (fun k => Fl.s k (cpt X x0 y) / Fl.w0 (cpt X x0 y)) = 0
    simp only [hsy, zero_div]
    rfl
  obtain ⟨k0, hk0⟩ := HE.coord_ne_of_det (f := fun z => sig X Fl.w0 Fl.s (cpt X x0 z))
    (by have := Xa.n_ge; omega) hdet
  have hsd : ∀ k, DifferentiableOn ℂ (fun z => Fl.s k (cpt X x0 z)) (OmF X x0) :=
    fun k => comp_cpt_diffOn X (hs k).1 x0
  have hk0' : ¬ (fun z => Fl.s k0 (cpt X x0 z)) =ᶠ[𝓝 0] 0 := by
    intro h
    apply hk0
    filter_upwards [h] with z hz
    show Fl.s k0 (cpt X x0 z) / Fl.w0 (cpt X x0 z) = 0
    rw [show Fl.s k0 (cpt X x0 z) = 0 from hz, zero_div]
  have hgn := HE.hgn_of hO (hC r X x0 ho) (hsd k0) h00 hk0'
  have hm : 0 < m := hbb.trans hbm
  have hq : 0 < 1 - bb / m := by rw [sub_pos, div_lt_one hm]; exact hbm
  have hlevi : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      (1 - bb / m) * (leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ) ≤
      (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) z ξ).re := by
    intro z hz ξ
    rw [psie_levi X x0 ho Xa.Fp Xa.L ψ hψs bb hz ξ]
    have h1 := hmar z hz ξ
    have h2 : bb * leviRh X x0 z ξ ≤ bb / m * (leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ) := by
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg hbb.le hm.le)
      rwa [← mul_assoc, div_mul_cancel₀ _ hm.ne'] at this
    nlinarith
  have hψl : ∀ y ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) y ξ).re := by
    intro y hy ξ
    refine le_trans ?_ (hlevi y hy ξ)
    have := hstr y hy ξ
    have := hLnn y hy ξ
    exact mul_nonneg hq.le (by nlinarith)
  have hgL : ContDiffOn ℝ ∞ (fun w => phla X Xa.L (cpt X x0 w)) (OmF X x0) :=
    fun z hz => (phla_cpt_cdAt X x0 hz Xa.L).contDiffWithinAt
  obtain ⟨cL, hcL, hcLb⟩ := HE.levi_unif hO hgL (isCompact_closedBall _ _) hball
    (fun z hz ξ hξ => Xa.posL x0 hx0 z (hball hz) ξ hξ)
  have hc : 0 < (1 - bb / m) * (2 * η) * cL := by positivity
  have hpos : ∀ y ∈ closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)), ∀ ξ : Fin (nd X) → ℂ,
      (1 - bb / m) * (2 * η) * cL * ∑ j, ‖ξ j‖ ^ 2 ≤
        (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) y ξ).re := by
    intro y hy ξ
    refine le_trans ?_ (hlevi y (hball hy) ξ)
    have h1 := hcLb y hy ξ
    have h2 := hstr y (hball hy) ξ
    have h3 : (1 - bb / m) * (2 * η) * (cL * ∑ j, ‖ξ j‖ ^ 2) ≤
        (1 - bb / m) * (2 * η * leviO X x0 (phla X Xa.L) y ξ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hq.le
    nlinarith
  obtain ⟨F, hFd, hI⟩ := HE.interp_euclid hO (eF X x0) (eF_smooth X x0 ho) (eF_levi X x0 ho)
    (eF_compact X x0 ho) (fun y hy => eF_nonneg X x0 ho hy) (fun k z => Fl.s k (cpt X x0 z)) hsd k0
    hgn (psie X x0 Xa.Fp Xa.L ψ bb)
    (fun z hz => (psie_cdAt X x0 ho Xa.Fp Xa.L ψ hψs bb hz).contDiffWithinAt) hψl
    (min (δ / 2) (ρ / 4)) hε hball hiso _ hc hpos
  have hnull : volume {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} = 0 := by
    have hsub : {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} ⊆
        {y | y ∈ OmF X x0 ∧ Fl.s k0 (cpt X x0 y) = 0} := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have h0 := hy.2
      unfold HE.nsq at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).1 h0 k0
        (Finset.mem_univ _)
      exact Complex.normSq_eq_zero.1 this
    exact measure_mono_null hsub (HE.zeros_null hO (hsd k0) hgn)
  exact ⟨min (δ / 2) (ρ / 4), hε, hball, hiso, hnull, F, hFd, hI⟩
