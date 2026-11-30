-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_trajectory
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:02:05.93459+00:00
-- url     : https://prove2.me/submissions/3b765361-807f-4055-88f2-42a65ad29efe

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore
import Theorems.hex_4e.hex_39.Thm_FluidGreedyMatching_CliqueBomb_fl_trajR_props
import Theorems.hex_5e.hex_99.Thm_FluidGreedyMatching_CliqueBomb_fl_limDrift_lipschitz

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open FluidGreedyMatching.CliqueBomb

namespace FLHelp_trajectory

lemma trajR_zero (r : ℝ) : trajR r 0 = hubAsRatio r := by simp [trajR]
lemma trajR_one (r : ℝ) : trajR r 1 = hubAsRatio r := by simp [trajR]

lemma am_eq (z : Vec 8) : activeMass z = z 0 + z 1 + z 2 + z 3 + 2 * z 4 + z 5 + z 6 := rfl

lemma am_bounds (z : Vec 8) (h : ∀ i, 0 ≤ z i ∧ z i ≤ 2) :
    z 0 + z 1 ≤ activeMass z ∧ activeMass z ≤ 16 := by
  rw [am_eq]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, h6.1, h6.2]

lemma ratio_bounds (R x : ℝ) (hx1 : 1 ≤ x) (hxR : x ≤ R) :
    1 / (R * gamma R) ≤ (x + 2) / (x * gamma x) ∧ (x + 2) / (x * gamma x) ≤ 1 := by
  have hxg : 0 < x * gamma x := by unfold gamma; positivity
  have hRg : 0 < R * gamma R := by
    unfold gamma; have : (0:ℝ) < R := by linarith
    positivity
  have hmono : x * gamma x ≤ R * gamma R := by
    have hx0 : (0:ℝ) ≤ x := by linarith
    have hR0 : (0:ℝ) ≤ R := by linarith
    unfold gamma
    nlinarith [mul_nonneg (sub_nonneg.2 hxR)
      (by positivity : (0:ℝ) ≤ R ^ 2 + R * x + x ^ 2 + 3 * R + 3 * x + 3)]
  constructor
  · rw [div_le_div_iff₀ hRg hxg]; nlinarith
  · rw [div_le_one hxg]; unfold gamma; nlinarith

lemma small_mul_lt (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : L * (ε / (L + 1)) < ε := by
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith

end FLHelp_trajectory

open FLHelp_trajectory

theorem solution (R : ℝ) (hR : 1 < R) :
    ∃ (T K : ℝ) (ζ : ℝ → Vec 8), 0 < T ∧ T ≤ 6 ∧ 0 ≤ K ∧
      ζ 0 = ![1, 1, 1, 1, 1, 0, 0, 0] ∧ ζ T = trajR R ∧
      (∀ τ ∈ Set.Icc 0 T, (∀ i, 0 ≤ ζ τ i ∧ ζ τ i ≤ 2) ∧
        hubAsRatio R ≤ ζ τ 0 ∧ hubAsRatio R ≤ ζ τ 1) ∧
      (∀ τ ∈ Set.Icc 0 T, ∀ τ' ∈ Set.Icc 0 T, ‖ζ τ - ζ τ'‖ ≤ K * |τ - τ'|) ∧
      (∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → τ + δ ≤ T →
        ‖ζ (τ + δ) - ζ τ - δ • limDrift true (ζ τ)‖ ≤ K * δ ^ 2) := by
  obtain ⟨hderiv, htraj1, hbd, hanti, hpos, h6⟩ := fl_trajR_props
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ,
      φ = fun x => activeMass (trajR x) * ((x + 2) / (x * gamma x)) := ⟨_, rfl⟩
  have hd : ∀ r : ℝ, 1 ≤ r → HasDerivAt trajR (φ r • limDrift true (trajR r)) r := by
    intro r hr; rw [hφ]; exact hderiv r hr
  have hT6 : ∫ x in (1 : ℝ)..R, φ x ≤ 6 := by rw [hφ]; exact h6 R hR.le
  clear hderiv h6
  set e := hubAsRatio R with he_def
  have he : 0 < e := hpos R hR.le
  obtain ⟨L, hL0, hL⟩ := fl_limDrift_lipschitz true e he
  have hR1 : (1 : ℝ) ∈ Set.Icc 1 R := ⟨le_refl _, hR.le⟩
  have hRR : R ∈ Set.Icc 1 R := ⟨hR.le, le_refl _⟩
  -- box membership
  have hhub : ∀ x ∈ Set.Icc 1 R, e ≤ hubAsRatio x := fun x hx =>
    hanti (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hR.le) hx.2
  have hbox : ∀ x ∈ Set.Icc 1 R, inBox e (trajR x) := by
    intro x hx
    refine ⟨fun i => ⟨(hbd x hx.1 i).1, by linarith [(hbd x hx.1 i).2]⟩, ?_, ?_⟩
    · rw [trajR_zero]; exact hhub x hx
    · rw [trajR_one]; exact hhub x hx
  have hFlip : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R,
      ‖limDrift true (trajR x) - limDrift true (trajR y)‖ ≤ L * ‖trajR x - trajR y‖ := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
    rw [Pi.sub_apply, Real.norm_eq_abs]; exact hL _ _ (hbox x hx) (hbox y hy) i
  have hdiam : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, ‖trajR x - trajR y‖ ≤ 2 := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => ?_)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have := hbd x hx.1 i; have := hbd y hy.1 i
    constructor <;> linarith
  set BF := ‖limDrift true (trajR 1)‖ + 2 * L with hBF_def
  have hBF0 : 0 ≤ BF := by positivity
  have hBF : ∀ x ∈ Set.Icc 1 R, ‖limDrift true (trajR x)‖ ≤ BF := by
    intro x hx
    have h1 := hFlip x hx 1 hR1
    have h2 := hdiam x hx 1 hR1
    calc _ ≤ ‖limDrift true (trajR 1)‖ +
          ‖limDrift true (trajR x) - limDrift true (trajR 1)‖ := norm_le_insert' _ _
      _ ≤ _ := by nlinarith
  -- bounds on φ
  set c := 2 * e * (1 / (R * gamma R)) with hc_def
  have hRg : 0 < R * gamma R := by
    unfold gamma; have : (0:ℝ) < R := by linarith
    positivity
  have hc : 0 < c := by positivity
  have hφb : ∀ x ∈ Set.Icc 1 R, c ≤ φ x ∧ φ x ≤ 16 := by
    intro x hx
    obtain ⟨ham1, ham2⟩ := am_bounds (trajR x) (hbd x hx.1)
    obtain ⟨hr1, hr2⟩ := ratio_bounds R x hx.1 hx.2
    rw [trajR_zero, trajR_one] at ham1
    have hh := hhub x hx
    have hr0 : 0 ≤ 1 / (R * gamma R) := by positivity
    rw [hφ]
    constructor
    · exact mul_le_mul (by linarith) hr1 hr0 (by linarith)
    · have : 0 ≤ activeMass (trajR x) := by linarith
      calc activeMass (trajR x) * ((x + 2) / (x * gamma x))
          ≤ 16 * 1 := mul_le_mul ham2 hr2 (le_trans hr0 hr1) (by norm_num)
        _ = 16 := by norm_num
  -- continuity
  have htc : ContinuousOn trajR (Set.Icc 1 R) := fun x hx =>
    (hd x hx.1).continuousAt.continuousWithinAt
  have hamc : ContinuousOn (fun x => activeMass (trajR x)) (Set.Icc 1 R) :=
    (LinearMap.continuous_of_finiteDimensional activeMass).comp_continuousOn htc
  have hrc : ContinuousOn (fun x : ℝ => (x + 2) / (x * gamma x)) (Set.Icc 1 R) := by
    apply ContinuousOn.div (by fun_prop) (by unfold gamma; fun_prop)
    intro x hx; unfold gamma; have := hx.1
    have : (0:ℝ) < x := by linarith
    positivity
  have hφc : ContinuousOn φ (Set.Icc 1 R) := by rw [hφ]; exact hamc.mul hrc
  have hFc : ContinuousOn (fun x => limDrift true (trajR x)) (Set.Icc 1 R) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 htc x hx (ε / (L + 1)) (by positivity)
    refine ⟨δ, hδ, fun y hy hyx => ?_⟩
    rw [dist_eq_norm]
    calc ‖_‖ ≤ L * ‖trajR y - trajR x‖ := hFlip y hy x hx
      _ ≤ L * (ε / (L + 1)) := by
          gcongr; rw [← dist_eq_norm]; exact (hδ' y hy hyx).le
      _ < ε := small_mul_lt L ε hL0 hε
  have hfc : ContinuousOn (fun x => φ x • limDrift true (trajR x)) (Set.Icc 1 R) :=
    hφc.smul hFc
  have hsub : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      Set.uIcc a b ⊆ Set.Icc 1 R := by
    intro a b ha hb hab; rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha.1 hb.2
  -- primitive
  obtain ⟨τf, hτf⟩ : ∃ τf : ℝ → ℝ, τf = fun x => ∫ t in (1 : ℝ)..x, φ t := ⟨_, rfl⟩
  have hτ1 : τf 1 = 0 := by rw [hτf]; simp
  have hτdiff : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      τf b - τf a = ∫ t in a..b, φ t := by
    intro a b ha hb hab
    rw [hτf]
    apply intervalIntegral.integral_interval_sub_left
    · exact (hφc.mono (hsub 1 b hR1 hb hb.1)).intervalIntegrable
    · exact (hφc.mono (hsub 1 a hR1 ha ha.1)).intervalIntegrable
  have hτb : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      c * (b - a) ≤ τf b - τf a ∧ τf b - τf a ≤ 16 * (b - a) := by
    intro a b ha hb hab
    rw [hτdiff a b ha hb hab]
    have hint : IntervalIntegrable φ volume a b := (hφc.mono (hsub a b ha hb hab)).intervalIntegrable
    have hmem : ∀ x ∈ Set.Icc a b, x ∈ Set.Icc 1 R := fun x hx =>
      ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
    constructor
    · have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := c)) hint
        (fun x hx => (hφb x (hmem x hx)).1)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
    · have := intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (c := (16:ℝ)))
        (fun x hx => (hφb x (hmem x hx)).2)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
  have hsep : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, c * |y - x| ≤ |τf y - τf x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · have := (hτb x y hx hy hxy).1
      rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonneg (by nlinarith)]; exact this
    · have := (hτb y x hy hx hyx).1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyx), abs_sub_comm,
        abs_of_nonneg (by nlinarith)]; exact this
  have hτc : ContinuousOn τf (Set.Icc 1 R) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 1) (b := R)
      (f := φ) (by rw [Set.uIcc_of_le hR.le]; exact hφc.integrableOn_compact isCompact_Icc)
    rw [Set.uIcc_of_le hR.le] at this
    rw [hτf]; exact this
  -- the trajectory increments
  have htrajdiff : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      trajR b - trajR a = ∫ t in a..b, φ t • limDrift true (trajR t) := by
    intro a b ha hb hab
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; exact hd x (hsub a b ha hb hab hx).1
    · exact (hfc.mono (hsub a b ha hb hab)).intervalIntegrable
  have hmemIoc : ∀ a b x, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b → x ∈ Set.uIoc a b →
      x ∈ Set.Icc 1 R ∧ a ≤ x ∧ x ≤ b := by
    intro a b x ha hb hab hx
    rw [Set.uIoc_of_le hab] at hx
    exact ⟨⟨le_trans ha.1 hx.1.le, le_trans hx.2 hb.2⟩, hx.1.le, hx.2⟩
  have hlip0 : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      ‖trajR b - trajR a‖ ≤ 16 * BF * (b - a) := by
    intro a b ha hb hab
    rw [htrajdiff a b ha hb hab]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 16 * BF)
      (f := fun t => φ t • limDrift true (trajR t)) (by
        intro x hx
        obtain ⟨hx1, -, -⟩ := hmemIoc a b x ha hb hab hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hφb x hx1).1])]
        exact mul_le_mul (hφb x hx1).2 (hBF x hx1) (norm_nonneg _) (by norm_num))
    rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this
  have hlip : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, ‖trajR y - trajR x‖ ≤ 16 * BF * |y - x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact hlip0 x y hx hy hxy
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyx)]; exact hlip0 y x hy hx hyx
  have hcons : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      ‖trajR b - trajR a - (τf b - τf a) • limDrift true (trajR a)‖ ≤
        16 * L * (16 * BF) * (b - a) ^ 2 := by
    intro a b ha hb hab
    have hint1 : IntervalIntegrable (fun t => φ t • limDrift true (trajR t)) volume a b :=
      (hfc.mono (hsub a b ha hb hab)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => φ t • limDrift true (trajR a)) volume a b :=
      ((hφc.smul continuousOn_const).mono (hsub a b ha hb hab)).intervalIntegrable
    have heq : trajR b - trajR a - (τf b - τf a) • limDrift true (trajR a) =
        ∫ t in a..b, (φ t • limDrift true (trajR t) - φ t • limDrift true (trajR a)) := by
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_smul_const,
        htrajdiff a b ha hb hab, hτdiff a b ha hb hab]
    rw [heq]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := 16 * L * (16 * BF) * (b - a))
      (f := fun t => φ t • limDrift true (trajR t) - φ t • limDrift true (trajR a)) (by
        intro x hx
        obtain ⟨hx1, hax, hxb⟩ := hmemIoc a b x ha hb hab hx
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hφb x hx1).1])]
        have h1 := hFlip x hx1 a ha
        have h2 := hlip a ha x hx1
        rw [abs_of_nonneg (sub_nonneg.2 hax)] at h2
        have h3 : ‖limDrift true (trajR x) - limDrift true (trajR a)‖ ≤ L * (16 * BF * (b - a)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (by nlinarith)) hL0)
        calc φ x * ‖limDrift true (trajR x) - limDrift true (trajR a)‖
            ≤ 16 * (L * (16 * BF * (b - a))) :=
              mul_le_mul (hφb x hx1).2 h3 (norm_nonneg _) (by norm_num)
          _ = 16 * L * (16 * BF) * (b - a) := by ring)
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at this
    calc _ ≤ 16 * L * (16 * BF) * (b - a) * (b - a) := this
      _ = _ := by ring
  -- inverse
  set T := τf R with hT_def
  have hTpos : 0 < T := by
    have := (hτb 1 R hR1 hRR hR.le).1
    rw [hτ1] at this; nlinarith
  have hTle : T ≤ 6 := by rw [hT_def, hτf]; exact hT6
  set ρ : ℝ → ℝ := fun t => Classical.epsilon (fun r => r ∈ Set.Icc 1 R ∧ τf r = t) with hρ_def
  have hρ : ∀ t ∈ Set.Icc 0 T, ρ t ∈ Set.Icc 1 R ∧ τf (ρ t) = t := by
    intro t ht
    have hex : ∃ r, r ∈ Set.Icc 1 R ∧ τf r = t := by
      have := intermediate_value_Icc hR.le hτc (by rw [hτ1]; exact ht)
      obtain ⟨r, hr, hrt⟩ := this
      exact ⟨r, hr, hrt⟩
    exact Classical.epsilon_spec hex
  have huniq : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, τf x = τf y → x = y := by
    intro x hx y hy hxy
    have := hsep x hx y hy
    rw [hxy, sub_self, abs_zero] at this
    have h0 : |y - x| = 0 := le_antisymm (by
      by_contra hcon; push Not at hcon; nlinarith) (abs_nonneg _)
    rw [abs_eq_zero, sub_eq_zero] at h0; exact h0.symm
  have hρ0 : ρ 0 = 1 := by
    have h := hρ 0 ⟨le_refl _, hTpos.le⟩
    exact huniq _ h.1 1 hR1 (by rw [h.2, hτ1])
  have hρT : ρ T = R := by
    have h := hρ T ⟨hTpos.le, le_refl _⟩
    exact huniq _ h.1 R hRR (by rw [h.2])
  have hρmono : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, t ≤ t' → ρ t ≤ ρ t' := by
    intro t ht t' ht' htt
    by_contra hcon; push Not at hcon
    have := (hτb (ρ t') (ρ t) (hρ t' ht').1 (hρ t ht).1 hcon.le).1
    rw [(hρ t ht).2, (hρ t' ht').2] at this
    nlinarith
  -- the curve
  set K := max (16 * BF / c) (16 * L * (16 * BF) / c ^ 2) with hK_def
  have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨T, K, fun t => trajR (ρ t), hTpos, hTle, hK0, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hρ0, htraj1]
  · simp only [hρT]
  · intro t ht
    have hr := (hρ t ht).1
    refine ⟨hbd (ρ t) hr.1, ?_, ?_⟩
    · show e ≤ trajR (ρ t) 0
      rw [trajR_zero]; exact hhub _ hr
    · show e ≤ trajR (ρ t) 1
      rw [trajR_one]; exact hhub _ hr
  · intro t ht t' ht'
    have h1 := hlip (ρ t') (hρ t' ht').1 (ρ t) (hρ t ht).1
    have h2 := hsep (ρ t') (hρ t' ht').1 (ρ t) (hρ t ht).1
    rw [(hρ t ht).2, (hρ t' ht').2] at h2
    have h3 : |ρ t - ρ t'| ≤ |t - t'| / c := by rw [le_div_iff₀ hc]; linarith
    calc ‖trajR (ρ t) - trajR (ρ t')‖ ≤ 16 * BF * |ρ t - ρ t'| := h1
      _ ≤ 16 * BF * (|t - t'| / c) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * BF / c * |t - t'| := by ring
      _ ≤ K * |t - t'| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · intro t δ ht hδ htδ
    have hmt : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
    have hmtδ : t + δ ∈ Set.Icc 0 T := ⟨by linarith, htδ⟩
    have hab := hρmono t hmt (t + δ) hmtδ (by linarith)
    have hc1 := hcons (ρ t) (ρ (t + δ)) (hρ t hmt).1 (hρ (t + δ) hmtδ).1 hab
    rw [(hρ t hmt).2, (hρ (t + δ) hmtδ).2, add_sub_cancel_left] at hc1
    have hsp := (hτb (ρ t) (ρ (t + δ)) (hρ t hmt).1 (hρ (t + δ) hmtδ).1 hab).1
    rw [(hρ t hmt).2, (hρ (t + δ) hmtδ).2, add_sub_cancel_left] at hsp
    have hd0 : 0 ≤ ρ (t + δ) - ρ t := sub_nonneg.2 hab
    have hsq : (ρ (t + δ) - ρ t) ^ 2 ≤ δ ^ 2 / c ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : c * (ρ (t + δ) - ρ t) ≤ δ := hsp
      nlinarith [mul_nonneg hc.le hd0]
    calc ‖trajR (ρ (t + δ)) - trajR (ρ t) - δ • limDrift true (trajR (ρ t))‖
        ≤ 16 * L * (16 * BF) * (ρ (t + δ) - ρ t) ^ 2 := hc1
      _ ≤ 16 * L * (16 * BF) * (δ ^ 2 / c ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 16 * L * (16 * BF) / c ^ 2 * δ ^ 2 := by ring
      _ ≤ K * δ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
