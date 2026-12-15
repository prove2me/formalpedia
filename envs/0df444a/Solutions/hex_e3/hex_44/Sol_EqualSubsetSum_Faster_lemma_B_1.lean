-- Prove2me | solution 1 for EqualSubsetSum.Faster.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:01:33.633577+00:00
-- url     : https://prove2.me/submissions/51497f77-3c02-41a0-99dd-e27f3e58e23c

import Mathlib
import Definitions.hex_3b.hex_33.Def_EqualSubsetSum_Faster_Exponents

open EqualSubsetSum.Faster Real Set

namespace B1Aux

lemma H_ninth_gt : (1:ℝ)/2 < H (1/9) := by
  unfold H
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hl2]
  have h1 : binEntropy (1/9) = (1/3) * Real.log 2 + Real.log (9/8) := by
    simp only [binEntropy]
    have e1 : ((1:ℝ)/9)⁻¹ = 2^3 * (9/8) := by norm_num
    have e2 : (1 - (1:ℝ)/9)⁻¹ = 9/8 := by norm_num
    rw [e1, e2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 < 6 * Real.log (9/8) := by
    have : (6:ℝ) * Real.log (9/8) = Real.log ((9/8)^6) := by
      rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [h1]; linarith

lemma H_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) : H a ≤ H b := by
  unfold H
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hl2.le
  exact binEntropy_strictMonoOn.monotoneOn ⟨ha, by linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hab

lemma H_gt_half {p : ℝ} (hp : 1/9 ≤ p) (hp' : p ≤ 1/3) : 1/2 < H p :=
  lt_of_lt_of_le H_ninth_gt (H_mono (by norm_num) hp (by linarith))

/-- `H x - x` strictly increasing on `[1/9,1/3]`. -/
lemma H_sub_strictMono : StrictMonoOn (fun x => H x - x) (Icc (1/9) (1/3)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold H; fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨h1, h2⟩ := hx
    have hd : HasDerivAt (fun x => H x - x) ((Real.log (1 - x) - Real.log x) / Real.log 2 - 1) x := by
      unfold H
      exact ((hasDerivAt_binEntropy (by linarith) (by linarith)).div_const _).sub (hasDerivAt_id x)
    rw [hd.deriv, sub_pos, lt_div_iff₀ hl2, one_mul, ← Real.log_div (by linarith) (by linarith)]
    exact Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ (by linarith)]; linarith)

lemma mul_binEntropy_div {u q : ℝ} (hu : 0 < u) :
    u * binEntropy (q / u) = negMulLog q + negMulLog (u - q) - negMulLog u := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have e : 1 - q / u = (u - q) / u := by field_simp
  rw [e]
  have key : ∀ a : ℝ, u * negMulLog (a / u) = negMulLog a - a / u * negMulLog u := by
    intro a
    simp only [negMulLog]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rw [Real.log_div ha hu.ne']
    field_simp
    ring
  rw [mul_add, key, key]
  field_simp
  ring

lemma nml_step {q' u' δ : ℝ} (hq : 0 ≤ q') (hδ : 0 < δ) (h : 2 * q' + δ ≤ u') :
    negMulLog q' - negMulLog u' < negMulLog (q' + δ) - negMulLog (u' + δ) - δ * Real.log 2 := by
  have hm : StrictMonoOn (fun s => negMulLog (q' + s) - negMulLog (u' + s) - s * Real.log 2)
      (Icc 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · fun_prop
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨h1, h2⟩ := hs
      have hd : HasDerivAt (fun s => negMulLog (q' + s) - negMulLog (u' + s) - s * Real.log 2)
          ((-Real.log (q' + s) - 1) * 1 - (-Real.log (u' + s) - 1) * 1 - 1 * Real.log 2) s := by
        have a1 := (hasDerivAt_negMulLog (x := q' + s) (by linarith)).comp s
          ((hasDerivAt_id s).const_add q')
        have a2 := (hasDerivAt_negMulLog (x := u' + s) (by linarith)).comp s
          ((hasDerivAt_id s).const_add u')
        exact (a1.sub a2).sub ((hasDerivAt_id s).mul_const _)
      rw [hd.deriv]
      have : Real.log 2 + Real.log (q' + s) < Real.log (u' + s) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_lt_log (by positivity) (by linarith)
      linarith
  have := hm ⟨le_refl 0, hδ.le⟩ ⟨hδ.le, le_refl δ⟩ hδ
  simpa using this

lemma H_cont : Continuous H := by unfold H; fun_prop

lemma exists_min (p : ℝ) (hp : p < 1) :
    ∃ q ∈ Icc (0:ℝ) ((1 - p) / 2), IsMinOn (stepTwoObjective p) (Icc 0 ((1 - p) / 2)) q ∧
      Cstep p = stepTwoObjective p q := by
  have hc : Continuous (stepTwoObjective p) := by
    unfold stepTwoObjective; have := H_cont; fun_prop
  obtain ⟨q, hq, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (1 - p) / 2)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hc.continuousOn
  refine ⟨q, hq, hmin, ?_⟩
  unfold Cstep
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ hq, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

lemma g_eq (p q : ℝ) (hp : p < 1) :
    (1 - p) * (1 - H (q / (1 - p))) =
      (1 - p) - (negMulLog q + negMulLog ((1 - p) - q) - negMulLog (1 - p)) / Real.log 2 := by
  unfold H
  rw [← mul_binEntropy_div (q := q) (by linarith : (0:ℝ) < 1 - p)]
  ring

lemma Cstep_strictMono : StrictMonoOn Cstep (Icc (1/9) (1/3)) := by
  intro p hp p' hp' hpp
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hp1', hp2'⟩ := hp'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨q', hq', hmin', hC'⟩ := exists_min p' (by linarith)
  obtain ⟨q, hq, hmin, hC⟩ := exists_min p (by linarith)
  obtain ⟨hq'0, hq'1⟩ := hq'
  set δ := p' - p with hδdef
  have hδ : 0 < δ := by linarith
  -- bound on q'
  have hH' : 1/2 < H p' := H_gt_half hp1' hp2'
  have hv0 : stepTwoObjective p' q' ≤ stepTwoObjective p' 0 :=
    hmin' ⟨le_refl 0, by linarith⟩
  have hbound : 2 * q' + δ ≤ 1 - p' := by
    unfold stepTwoObjective at hv0
    simp only [add_zero, zero_div, H, binEntropy_zero, sub_zero, mul_one] at hv0
    have h1 : H p' + q' ≤ max (binEntropy p' / Real.log 2) (1 - p') :=
      le_trans (le_max_left _ _) hv0
    unfold H at hH'
    rcases le_total (binEntropy p' / Real.log 2) (1 - p') with h | h
    · rw [max_eq_right h] at h1; unfold H at h1; linarith
    · rw [max_eq_left h] at h1; unfold H at h1; linarith
  -- candidate q
  have hHd : H p + δ < H p' := by
    have := H_sub_strictMono ⟨hp1, hp2⟩ ⟨hp1', hp2'⟩ hpp
    simp only at this; linarith
  have hqmem : q' + δ ∈ Icc (0:ℝ) ((1 - p) / 2) := ⟨by linarith, by linarith⟩
  have hle : Cstep p ≤ stepTwoObjective p (q' + δ) := hC ▸ hmin hqmem
  rw [hC']
  refine lt_of_le_of_lt hle ?_
  unfold stepTwoObjective
  apply max_lt
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [g_eq p _ (by linarith), g_eq p' _ (by linarith)]
    have e1 : 1 - p - (q' + δ) = 1 - p' - q' := by rw [hδdef]; ring
    have e2 : 1 - p = (1 - p') + δ := by rw [hδdef]; ring
    rw [e1, e2]
    have := nml_step hq'0 hδ (by linarith : 2 * q' + δ ≤ 1 - p')
    set X := negMulLog (q' + δ) + negMulLog (1 - p' - q') - negMulLog (1 - p' + δ)
    set Y := negMulLog q' + negMulLog (1 - p' - q') - negMulLog (1 - p')
    have hk : δ < (X - Y) / Real.log 2 := by
      rw [lt_div_iff₀ hl2]; simp only [X, Y]; linarith
    rw [sub_div] at hk
    linarith

lemma Cstep_cont : ContinuousOn Cstep (Icc (1/9) (1/3)) := by
  let F : ℝ → ℝ → ℝ := fun p s => max (H p + s * ((1 - p) / 2)) ((1 - p) * (1 - H (s / 2)))
  have hF : Continuous (Function.uncurry F) := by
    have := H_cont
    simp only [F, Function.uncurry_def]
    fun_prop
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).continuous_sInf (f := F) hF
  refine hc.continuousOn.congr ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hu : (0:ℝ) < (1 - p) / 2 := by linarith
  unfold Cstep
  have hcomp : F p = stepTwoObjective p ∘ (fun s => s * ((1 - p) / 2)) := by
    funext s
    simp only [F, Function.comp, stepTwoObjective]
    have hne : (1 - p) ≠ 0 := by linarith
    have : s * ((1 - p) / 2) / (1 - p) = s / 2 := by field_simp
    rw [this]
  show _ = sInf (F p '' Icc 0 1)
  rw [hcomp, Set.image_comp, Set.image_mul_right_Icc (by norm_num) hu.le]
  simp

lemma T_part (p : ℝ) (hp1 : 1/9 ≤ p) (hp2 : p ≤ 1/3) (q : ℝ) (hq : q ∈ Icc (0:ℝ) ((1 - p) / 2))
    (hmin : IsMinOn (stepTwoObjective p) (Icc 0 ((1 - p) / 2)) q) :
    Tstep p q = stepTwoObjective p q := by
  have hHp : 1/2 < H p := H_gt_half hp1 hp2
  obtain ⟨hq0, hq1⟩ := hq
  set f := H p + q with hf
  set g := (1 - p) * (1 - H (q / (1 - p))) with hg
  have hobj : stepTwoObjective p q = max f g := rfl
  have hfo : f ≤ max f g := le_max_left _ _
  have hℓ : H p + p + q + (1 - p) * H (q / (1 - p)) = 1 + f - g := by rw [hf, hg]; ring
  unfold Tstep
  rw [← hobj]
  apply max_eq_left
  apply max_le _ (by rw [hobj]; linarith)
  rw [hℓ, hobj]
  rcases le_or_gt f g with hfg | hfg
  · linarith
  rcases eq_or_lt_of_le hq0 with h0 | h0
  · subst h0
    have : g = 1 - p := by
      rw [hg]; simp [H]
    rw [this] at hfg ⊢
    have : f = H p := by rw [hf]; ring
    rw [this] at hfg ⊢
    rw [max_eq_left hfg.le]
    linarith
  · exfalso
    have hgc : ContinuousAt (fun y => (1 - p) * (1 - H (y / (1 - p)))) q := by
      have := H_cont; fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hgc (f - g) (by linarith)
    set y := max 0 (q - ε / 2) with hy
    have hy0 : 0 ≤ y := le_max_left _ _
    have hyq : y < q := max_lt h0 (by linarith)
    have hyq' : q - ε / 2 ≤ y := le_max_right _ _
    have hdist : dist y q < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hgy := hball hdist
    rw [Real.dist_eq, abs_lt] at hgy
    have hmy := hmin (show y ∈ Icc (0:ℝ) ((1 - p) / 2) from ⟨hy0, by linarith⟩)
    simp only [Set.mem_ofPred_eq] at hmy
    rw [hobj] at hmy
    unfold stepTwoObjective at hmy
    have : max (H p + y) ((1 - p) * (1 - H (y / (1 - p)))) < max f g := by
      rw [max_eq_left hfg.le]
      apply max_lt
      · linarith
      · linarith [hgy.2]
    linarith

end B1Aux

open B1Aux

theorem solution :
    ContinuousOn Cstep (Set.Icc (1 / 9) (1 / 3)) ∧
    StrictMonoOn Cstep (Set.Icc (1 / 9) (1 / 3)) ∧
    ∀ p ∈ Set.Icc (1 / 9 : ℝ) (1 / 3), ∃ q ∈ Set.Icc (0 : ℝ) ((1 - p) / 2),
      stepTwoObjective p q = Cstep p ∧ Tstep p q = Cstep p := by
  refine ⟨Cstep_cont, Cstep_strictMono, ?_⟩
  rintro p ⟨hp1, hp2⟩
  obtain ⟨q, hq, hmin, hC⟩ := exists_min p (by linarith)
  exact ⟨q, hq, hC.symm, by rw [T_part p hp1 hp2 q hq hmin, hC]⟩
