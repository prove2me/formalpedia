-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:08:50.948394+00:00
-- url     : https://prove2.me/submissions/bdeea183-be7a-468c-b5d8-316c3885c155

import Mathlib
import Definitions.hex_6e.hex_2e.Def_MoneyBurningTrade_IndependentSurplus_Supplement_ExponentialLaws
import Definitions.hex_45.hex_7e.Def_MoneyBurningTrade_IndependentSurplus_IsDSIC
import Definitions.hex_6e.hex_45.Def_MoneyBurningTrade_IndependentSurplus_IsIR
import Definitions.hex_ae.hex_a2.Def_MoneyBurningTrade_IndependentSurplus_IsWBB
import Definitions.hex_47.hex_98.Def_SecondBestBT_gft

open MeasureTheory
open MoneyBurningTrade.IndependentSurplus MoneyBurningTrade.IndependentSurplus.Supplement

set_option autoImplicit false

theorem solution (t : ℝ) (ht : 4 ≤ t) (M : SecondBestBT.Mechanism)
    (hM : IsMechanism (Set.Icc 0 t) M) (hdsic : IsDSIC (Set.Icc 0 t) M)
    (hir : IsIR (Set.Icc 0 t) M) (hwbb : IsWBB (Set.Icc 0 t) M) :
    SecondBestBT.gft (bdSellerLaw t) (bdBuyerLaw t) M.x =
      bdLambda t ^ 2 * Real.exp (-t) *
        ∫ r in (0 : ℝ)..t, r * Real.exp (-r) * tradeMass M t r := by
  set T : Set ℝ := Set.Icc 0 t with hT
  set S : Set (ℝ × ℝ) := T ×ˢ T with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  set x' : ℝ × ℝ → ℝ := S.indicator M.x with hx'
  set L := bdLambda t with hL
  have hLpos : 0 < L := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simp only [hL, bdLambda]; apply div_pos one_pos; linarith
  -- measurability of x'
  have hx'meas : Measurable x' := by
    apply measurable_of_restrict_of_restrict_compl hSm
    · have h1 : S.domRestrict x' =
          (fun q : T × T => M.x (q.1, q.2)) ∘ (MeasurableEquiv.Set.prod T T) := by
        funext q
        simp [Set.domRestrict, hx']
        rfl
      rw [h1]
      exact hM.1.comp (MeasurableEquiv.measurable _)
    · have h2 : Sᶜ.domRestrict x' = fun _ => 0 := by
        funext q
        simp [Set.domRestrict, hx', Set.indicator_of_notMem q.2]
      rw [h2]; exact measurable_const
  -- trade only when b ≥ s
  have hxzero : ∀ s ∈ T, ∀ b ∈ T, b < s → M.x (s, b) = 0 := by
    intro s hs b hb hlt
    have h1 := (hir s hs b hb).1
    have h2 := (hir s hs b hb).2
    have h3 := hwbb s hs b hb
    have h4 := (hM.2.2.2 s hs b hb).1
    nlinarith
  have hx'bdd : ∀ p, 0 ≤ x' p ∧ x' p ≤ 1 := by
    intro p
    by_cases hp : p ∈ S
    · rw [hx', Set.indicator_of_mem hp]
      exact hM.2.2.2 p.1 hp.1 p.2 hp.2
    · rw [hx', Set.indicator_of_notMem hp]; simp
  -- Step 1: rewrite gft as a Lebesgue integral
  set F : ℝ × ℝ → ℝ := fun p =>
    L ^ 2 * Real.exp (-t) * ((p.2 - p.1) * Real.exp (-(p.2 - p.1)) * x' p) with hF
  have step1 : SecondBestBT.gft (bdSellerLaw t) (bdBuyerLaw t) M.x = ∫ p, F p := by
    unfold SecondBestBT.gft bdSellerLaw bdBuyerLaw
    rw [prod_withDensity (by fun_prop) (by fun_prop), Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := F) (s := S) (μ := volume)]
    · apply setIntegral_congr_fun hSm
      intro p hp
      have hxp : x' p = M.x p := by rw [hx', Set.indicator_of_mem hp]
      simp only [hF, hxp, smul_eq_mul]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      have he : Real.exp (p.1 - t) * Real.exp (-p.2) = Real.exp (-t) * Real.exp (-(p.2 - p.1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [← hL]
      calc L * Real.exp (p.1 - t) * (L * Real.exp (-p.2)) * ((p.2 - p.1) * M.x p)
          = L ^ 2 * (Real.exp (p.1 - t) * Real.exp (-p.2)) * ((p.2 - p.1) * M.x p) := by ring
        _ = _ := by rw [he]; ring
    · intro p hp
      simp only [hF, hx', Set.indicator_of_notMem hp, mul_zero]
  have hFmeas : Measurable F := by
    simp only [hF]; fun_prop
  have hFint : Integrable F := by
    refine Integrable.mono' (g := S.indicator (fun _ => L ^ 2 * Real.exp (-t) * t)) ?_
      hFmeas.aestronglyMeasurable ?_
    · rw [integrable_indicator_iff hSm]
      have : volume S < ⊤ := by
        rw [hS, hT]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      exact integrableOn_const this.ne
    · refine ae_of_all _ (fun p => ?_)
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        have hc : 0 < L ^ 2 * Real.exp (-t) := by positivity
        by_cases hlt : p.2 < p.1
        · have : x' p = 0 := by
            rw [hx', Set.indicator_of_mem hp]; exact hxzero p.1 hp.1 p.2 hp.2 hlt
          simp only [hF, this, mul_zero, norm_zero]; positivity
        · replace hlt := not_lt.mp hlt
          have h0 : 0 ≤ p.2 - p.1 := by linarith
          have h1 : p.2 - p.1 ≤ t := by linarith [hp.1.1, hp.2.2]
          have he : Real.exp (-(p.2 - p.1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hep : 0 < Real.exp (-(p.2 - p.1)) := Real.exp_pos _
          obtain ⟨hx0, hx1⟩ := hx'bdd p
          have hq : 0 ≤ (p.2 - p.1) * Real.exp (-(p.2 - p.1)) * x' p := by positivity
          have hq2 : (p.2 - p.1) * Real.exp (-(p.2 - p.1)) * x' p ≤ t := by
            calc (p.2 - p.1) * Real.exp (-(p.2 - p.1)) * x' p ≤ t * 1 * 1 := by gcongr
              _ = t := by ring
          simp only [hF, Real.norm_eq_abs]
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hq2 hc.le
      · rw [Set.indicator_of_notMem hp]
        simp [hF, hx', Set.indicator_of_notMem hp]
  set e := MeasurableEquiv.shearAddRight ℝ with he
  have he_apply : ∀ z : ℝ × ℝ, e z = (z.1, z.1 + z.2) := fun z => rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]; exact measurePreserving_prod_add volume volume
  have hFe : Integrable (F ∘ e) := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hFint
  have step2 : ∫ p, F p = ∫ r, ∫ v, F (e (v, r)) := by
    rw [← hmp.integral_comp' F]
    rw [Measure.volume_eq_prod] at hFe ⊢
    exact integral_prod_symm (fun z => F (e z)) hFe
  have inner : ∀ r, ∫ v, F (e (v, r)) = L ^ 2 * Real.exp (-t) *
      (Set.Ioc 0 t).indicator (fun r => r * Real.exp (-r) * tradeMass M t r) r := by
    intro r
    have hfun : (fun v => F (e (v, r))) =
        fun v => L ^ 2 * Real.exp (-t) * (r * Real.exp (-r) * x' (v, v + r)) := by
      funext v; simp only [hF, he_apply, add_sub_cancel_left]
    rw [hfun, integral_const_mul, integral_const_mul]
    congr 1
    by_cases hr : r ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hr]
      congr 1
      have hmem : ∀ v, (v, v + r) ∈ S ↔ v ∈ Set.Icc 0 (t - r) := by
        intro v
        simp only [hS, hT, Set.mem_prod, Set.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith [hr.1]⟩, by linarith [hr.1], by linarith⟩
      have hfun2 : (fun v => x' (v, v + r)) =
          (Set.Icc 0 (t - r)).indicator (fun v => M.x (v, v + r)) := by
        funext v
        simp only [hx', Set.indicator_apply, hmem v]
      rw [hfun2, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hr.2])]
      rfl
    · rw [Set.indicator_of_notMem hr]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hr
      rcases hr with hr | hr
      · rcases hr.lt_or_eq with hr | hr
        · have hz : (fun v => x' (v, v + r)) = fun _ => 0 := by
            funext v
            by_cases hv : (v, v + r) ∈ S
            · rw [hx', Set.indicator_of_mem hv]
              exact hxzero v hv.1 (v + r) hv.2 (by linarith)
            · rw [hx', Set.indicator_of_notMem hv]
          rw [hz]; simp
        · subst hr; simp
      · have hz : (fun v => x' (v, v + r)) = fun _ => 0 := by
          funext v
          have hv : (v, v + r) ∉ S := by
            rintro ⟨h1, h2⟩
            simp only [hT, Set.mem_Icc] at h1 h2
            linarith [h1.1, h2.2]
          rw [hx', Set.indicator_of_notMem hv]
        rw [hz]; simp
  rw [step1, step2]
  simp_rw [inner]
  rw [integral_const_mul, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by linarith)]
