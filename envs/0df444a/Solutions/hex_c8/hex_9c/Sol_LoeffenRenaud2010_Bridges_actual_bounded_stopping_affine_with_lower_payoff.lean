-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_bounded_stopping_affine_with_lower_payoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:27:28.626681+00:00
-- url     : https://prove2.me/submissions/041e3fcb-44e6-4a22-989b-3f334f12560e

import Theorems.hex_a9.hex_ca.Thm_LoeffenRenaud2010_Bridges_actual_bounded_stopping_polynomial_cash_budget
import Theorems.hex_6f.hex_83.Thm_LoeffenRenaud2010_Bridges_actual_constant_left_exponential_approximation
import Theorems.hex_c3.hex_60.Thm_LoeffenRenaud2010_Bridges_actual_generator_perturbation_bound
import Theorems.hex_aa.hex_28.Thm_LoeffenRenaud2010_Bridges_actual_stopped_reserve_upper_from_no_upward_jump
import Theorems.hex_74.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_generator_upper_clip_error
import Theorems.hex_0e.hex_21.Thm_LoeffenRenaud2010_Bridges_smooth_affine_upper_clip
import Theorems.hex_a3.hex_ee.Thm_LoeffenRenaud2010_Bridges_negative_first_moment_tails_vanish
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q x B S K L : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hxB : x ≤ B)
    (hK : 0 ≤ K) (hL : 0 < L)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-1:ℝ)) X.ν)
    (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (hN : ∀ t ≤ -L, w t = S+K*t)
    (hH : ∀ t ∈ Icc 0 B, 1 ≤ deriv w t ∧ X.GeneratorIntegrable w t ∧ X.generator w t ≤ q*w t)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (T : ℝ≥0) (hT : 0 < T) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hs : ∀ z, σ z ≤ T) (hsR : ∀ z, (σ z : ℝ≥0∞) ≤ ruinTime X x D z)
    (hPre : ∀ z t, t < σ z → x+X.X t z ≤ B)
    (R : Ω → ℝ) (hR : Integrable R P)
    (hLower : ∀ᵐ z ∂P, R z ≤ Real.exp (-q*(σ z:ℝ))*w
      (if σ z=0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)) :
    let Cash := fun z =>
      (∫⁻ t in paymentTimes (ruinTime X x D z) ∩
        {t | t < (σ z : ℝ) ∨ t = 0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D z)).toReal
    Integrable Cash P ∧ (∫ z, Cash z ∂P)+(∫ z, R z ∂P) ≤ w x := by
  letI : IsProbabilityMeasure P := X.isProbability
  intro Cash
  let z := fun a => if σ a=0 then x-rightLimit D 0 a else riskProcess X x D (σ a) a
  have hz (a : Ω) : z a ≤ B :=
    LoeffenRenaud2010.Bridges.actual_stopped_reserve_upper_from_no_upward_jump
      X D hD.1.1 x B hxB a (σ a) (hPre a)
  let C := X.σ^2/2 + |X.c| + 2*(∫ y in Iio (0:ℝ), min 1 (y^2) ∂X.ν) + q
  have hC : 0 ≤ C := by
    have H : 0 ≤ ∫ y in Iio (0:ℝ), min 1 (y^2) ∂X.ν :=
      integral_nonneg (fun _ => le_min zero_le_one (sq_nonneg _))
    dsimp [C]
    positivity
  have hB (n : ℕ) (hnL : L ≤ (n:ℝ)+1) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
      Integrable Cash P ∧ (1-δ)*(∫ a, Cash a ∂P)+(∫ a, R a ∂P) ≤
        w x+K*(∫ y in Iic (-(n+1:ℝ)),|y| ∂X.ν)*(T:ℝ)+δ*(C*(T:ℝ)+2) := by
    let M : ℝ := n+1
    have hM : 0 < M := by dsimp [M]; positivity
    obtain ⟨g,hg,hEq,hConst,hUw,hDg⟩ :=
      LoeffenRenaud2010.Bridges.smooth_affine_upper_clip w S K L M hK hnL hw hN
    let E := K*(∫ y in Iic (-M), |y| ∂X.ν)
    have hE : 0 ≤ E := mul_nonneg hK (integral_nonneg (fun _ => abs_nonneg _))
    have hgH (u : ℝ) (hu : u ∈ Icc 0 B) :
        1 ≤ deriv g u ∧ X.GeneratorIntegrable g u ∧ X.generator g u-q*g u ≤ E := by
      obtain ⟨hd,hwi,hUl⟩ := hH u hu
      have ⟨he,hde,hgi,hUg⟩ := LoeffenRenaud2010.Bridges.actual_generator_upper_clip_error
        X w g M K u hM hK hu.1 hg.continuous.measurable hw.continuous.measurable
          (hm.mono_set (Iic_subset_Iic.mpr (by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) n])))
          hEq (fun t ht => ⟨sub_nonneg.mpr (hUw t),by
            simpa [max_eq_left (neg_nonpos.mpr hM.le)] using hDg t ht⟩) hwi
      refine ⟨hde.symm ▸ hd,hgi,?_⟩
      rw [he]
      linarith
    obtain ⟨J,c,hf,hErr⟩ := LoeffenRenaud2010.Bridges.actual_constant_left_exponential_approximation
      g (M+1) (S-K*M) B δ hg (fun t ht => hConst t (by linarith)) hδ
    let f := fun t => ∑ i ∈ Finset.range J, c i*Real.exp ((i:ℝ)*t)
    have hfH (u : ℝ) (hu : u ∈ Icc 0 B) :
        1-δ ≤ deriv f u ∧ X.generator f u-q*f u ≤ E+δ*C := by
      obtain ⟨hd,hgi,hU⟩ := hgH u hu
      have h := (LoeffenRenaud2010.Bridges.actual_generator_perturbation_bound
        X g f hg hf q δ B u hq.le hδ.le hu.2 (fun t ht => (hErr t ht).1)
        (fun t ht => (hErr t ht).2.1) (fun t ht => (hErr t ht).2.2) hgi).2
      have hgrad := (abs_le.mp (hErr u hu.2).2.1).1
      refine ⟨by linarith,?_⟩
      exact h.trans (add_le_add_left hU (δ*C))
    obtain ⟨hCi,hTi,hB⟩ := LoeffenRenaud2010.Bridges.actual_bounded_stopping_polynomial_cash_budget
      X hcomplete q x B (1-δ) (E+δ*C) hq hx hxB (sub_nonneg.mpr hδ₁)
       (add_nonneg hE (mul_nonneg hδ.le hC)) D hD T hT σ hσ hs hsR hPre J c hfH
    let V := fun a => Real.exp (-q*(σ a:ℝ))*f (z a)
    have hV : (∫ a, R a ∂P)-δ ≤ ∫ a, V a ∂P := by
      have H : (∫ a, R a-δ ∂P) ≤ ∫ a, V a ∂P := by
        refine integral_mono_ae (hR.sub (integrable_const δ)) hTi ?_
        filter_upwards [hLower] with a ha
        have hEδ : Real.exp (-q*(σ a:ℝ))*δ ≤ δ :=
          mul_le_of_le_one_left hδ.le (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (NNReal.coe_nonneg _)))
        have hDiff := (abs_le.mp (hErr (z a) (hz a)).1).1
        have hLw : w (z a) ≤ f (z a)+δ := by linarith [hUw (z a)]
        have hh := ha.trans (mul_le_mul_of_nonneg_left hLw (Real.exp_nonneg _))
        dsimp [V]
        change R a ≤ _ at hh
        linarith
      rwa [integral_sub hR (integrable_const δ),integral_const,probReal_univ,one_smul] at H
    have hFx : f x ≤ w x+δ := by
      have hh := (abs_le.mp (hErr x hxB).1).2
      have heq := hEq x (by linarith)
      linarith
    refine ⟨hCi,?_⟩
    change (1-δ)*(∫ a, Cash a ∂P)+(∫ a, V a ∂P) ≤ f x+(E+δ*C)*(T:ℝ) at hB
    dsimp [E] at hB
    nlinarith
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge L
  have hCash := (hB n₀ (by linarith) 1 zero_lt_one le_rfl).1
  refine ⟨hCash,?_⟩
  have H (n : ℕ) (hn : L ≤ (n:ℝ)+1) :
      (∫ a, Cash a ∂P)+(∫ a, R a ∂P) ≤
        w x+K*(∫ y in Iic (-(n+1:ℝ)),|y| ∂X.ν)*(T:ℝ) := by
    let δ := fun k : ℕ => 1/((k:ℝ)+1)
    have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh (k : ℕ) : 0 < δ k ∧ δ k ≤ 1 := by
      dsimp [δ]
      exact ⟨by positivity,(div_le_iff₀ (show 0<(k:ℝ)+1 by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])⟩
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub hδ
    have hleft := (h1.mul_const (∫ a, Cash a ∂P)).add (tendsto_const_nhds (x := ∫ a, R a ∂P))
    have hright := (tendsto_const_nhds (x := w x+K*(∫ y in Iic (-(n+1:ℝ)),|y| ∂X.ν)*(T:ℝ))).add
      (hδ.mul_const (C*(T:ℝ)+2))
    have hh' := le_of_tendsto_of_tendsto' hleft hright (fun k => (hB n hn _ (hh k).1 (hh k).2).2)
    simpa using hh'
  have htail := LoeffenRenaud2010.Bridges.negative_first_moment_tails_vanish X.ν hm
  have hright := (tendsto_const_nhds (x := w x)).add ((htail.const_mul K).mul_const (T:ℝ))
  have hh : ∀ᶠ n : ℕ in atTop, (∫ a, Cash a ∂P)+(∫ a, R a ∂P) ≤
      w x+K*(∫ y in Iic (-(n+1:ℝ)),|y| ∂X.ν)*(T:ℝ) :=
    (eventually_ge_atTop n₀).mono fun n hn => H n
      (by
        have h : (n₀:ℝ) ≤ n := by exact_mod_cast hn
        linarith)
  have := ge_of_tendsto hright hh
  simpa using this
