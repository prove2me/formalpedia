-- Prove2me | solution 1 for RegretMatching.Main.step_M11
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:04:47.583608+00:00
-- url     : https://prove2.me/submissions/1df40894-8ef3-40b2-a9e3-8b4356e4882c

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting
import Theorems.hex_19.hex_96.Thm_RegretMatching_Main_step_M3
import Theorems.hex_f1.hex_0a.Thm_RegretMatching_Main_step_M10

open RegretMatching.Main MeasureTheory ProbabilityTheory Filter Topology Finset

private lemma checkpoint_atTop : Tendsto tSeq atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0 < (5 : ℝ) / 3)).comp
    tendsto_natCast_atTop_atTop)

private lemma checkpoint_ratio :
    Tendsto (fun n : ℕ => (tSeq (n + 1) : ℝ) / tSeq n) atTop (𝓝 1) := by
  let p : ℕ → ℝ := fun n => (n : ℝ) ^ ((5 : ℝ) / 3)
  have hp : Tendsto p atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (5 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n => (tSeq n : ℝ) / p n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hp
  have hn : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 0 1 one_ne_zero
  have hpow : Tendsto (fun n => p (n + 1) / p n) atTop (𝓝 1) := by
    have hr := hn.rpow_const (p := (5 : ℝ) / 3) (Or.inl one_ne_zero)
    simp only [Real.one_rpow] at hr
    apply hr.congr
    intro n
    simpa only [p, Nat.cast_add, Nat.cast_one] using
      Real.div_rpow (show 0 ≤ (n : ℝ) + 1 by positivity) (Nat.cast_nonneg (α := ℝ) n) ((5 : ℝ) / 3)
  have hprod := ((hf.comp (tendsto_add_atTop_nat 1)).mul hpow).div hf one_ne_zero
  simp only [one_mul, div_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h₀ : p n ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have h₁ : p (n+1) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos n) _).ne'
  change (tSeq (n+1) : ℝ) / p (n+1) * (p (n+1) / p n) / ((tSeq n : ℝ) / p n) = _
  rw [div_div_eq_mul_div]
  field_simp

private lemma bracket (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (N t : ℕ) (ht : s N ≤ t) :
    ∃ n ≥ N, s n ≤ t ∧ t < s (n + 1) := by
  classical
  have hex : ∃ m : ℕ, t < s (N + m + 1) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hs (Ioi_mem_atTop t))
    exact ⟨K, hK _ (by omega)⟩
  let m := Nat.find hex
  refine ⟨N + m, by omega, ?_, Nat.find_spec hex⟩
  cases hm : m with
  | zero => simpa using ht
  | succ a =>
    have ha : a < Nat.find hex := by change a < m; omega
    exact le_of_not_gt (Nat.find_min hex ha)

private lemma interpolate (s : ℕ → ℕ) (x : ℕ → ℝ) (C : ℝ)
    (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun n => (s (n+1) : ℝ) / s n) atTop (𝓝 1))
    (hx : Tendsto (fun n => x (s n)) atTop (𝓝 0))
    (hinc : ∀ a v : ℕ, 1 ≤ a → 1 ≤ v → |x (a + v) - x a| ≤ C * ((v : ℝ) / a)) :
    Tendsto x atTop (𝓝 0) := by
  have herr : Tendsto (fun n => |C| * ((s (n+1) : ℝ) / s n - 1)) atTop (𝓝 0) := by
    simpa using (hr.sub_const 1).const_mul |C|
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨K, hK⟩ := hx (ε / 2) hhalf
  obtain ⟨L, hL⟩ := eventually_atTop.1 (((tendsto_order.1 herr).2 _ hhalf).and
    (hs (Ici_mem_atTop 1)))
  refine ⟨s (max K L), fun t ht => ?_⟩
  obtain ⟨n, hn, ha, hb⟩ := bracket s hs _ _ ht
  have hsmall := hK n ((le_max_left ..).trans hn)
  have ⟨hgap, hpos⟩ := hL n ((le_max_right ..).trans hn)
  change 1 ≤ s n at hpos
  change |C| * ((s (n+1) : ℝ) / s n - 1) < ε / 2 at hgap
  by_cases heq : s n = t
  · simpa [heq] using hsmall.trans (half_lt_self hε)
  have hv : 1 ≤ t - s n := by omega
  have h := hinc (s n) (t - s n) hpos hv
  rw [Nat.add_sub_of_le ha] at h
  have hden : 0 < (s n : ℝ) := by exact_mod_cast (by omega : 0 < s n)
  have hrat : ((t - s n : ℕ) : ℝ) / s n ≤ (s (n+1) : ℝ) / s n - 1 := by
    rw [Nat.cast_sub ha, sub_div, div_self hden.ne']
    gcongr
  have hdiff : dist (x t) (x (s n)) < ε / 2 := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h.trans (mul_le_mul (le_abs_self _) hrat (by positivity) (abs_nonneg _))) hgap
  exact (dist_triangle (x t) (x (s n)) 0).trans_lt (by linarith)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

private lemma regret_diagonal (u : ι → (∀ i, S i) → ℝ) {t : ℕ}
    (h : Fin t → (∀ i, S i)) (i : ι) (j : S i) : regretR u h i j j = 0 := by
  have hz : regretD u h i j j = 0 := by
    unfold regretD
    rw [Finset.sum_eq_zero, mul_zero]
    intro τ hτ
    have hj := (Finset.mem_filter.mp hτ).2
    rw [← hj, Function.update_eq_self, sub_self]
  simp [regretR, hz]

private lemma coord_sq_le_rho (u : ι → (∀ i, S i) → ℝ) {t : ℕ}
    (h : Fin t → (∀ i, S i)) (i : ι) (j k : S i) : (regretR u h i j k)^2 ≤ rho u i h := by
  classical
  by_cases hj : j = k
  · subst k
    rw [regret_diagonal, zero_pow (by decide : 2 ≠ 0)]
    unfold rho
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hmem : (j,k) ∈ (univ : Finset (S i)).offDiag := Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, hj⟩
    unfold rho
    exact Finset.single_le_sum (s := (univ : Finset (S i)).offDiag) (a := (j,k))
      (f := fun p : S i × S i => (regretR u h i p.1 p.2)^2) (fun _ _ => sq_nonneg _) hmem

private lemma coordinate_limit (u : ι → (∀ i, S i) → ℝ) {Ω : Type}
    (play : ℕ → Ω → (∀ i, S i)) (ω : Ω) (i : ι) (j k : S i)
    (h : Tendsto (fun n : ℕ => rho u i (hist play (tSeq (n+1)) ω)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => regretR u (hist play (tSeq (n+1)) ω) i j k) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (le_max_right _ _), ?_⟩
  intro b hb
  filter_upwards [(tendsto_order.1 h).2 _ (sq_pos_of_pos hb)] with n hn
  have hc := coord_sq_le_rho u (hist play (tSeq (n+1)) ω) i j k
  exact lt_of_not_ge fun hge => (hc.trans_lt hn).not_ge (pow_le_pow_left₀ hb.le hge 2)
end

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (p₁ : ∀ i, S i → ℝ) (hp₁ : ∀ i, p₁ i ∈ stdSimplex ℝ (S i))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (play : ℕ → Ω → (∀ i, S i)) (hplay : IsPlay (rmMixed u μ p₁) P play)
    (i : ι) (j k : S i) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => regretR u (hist play (t + 1) ω) i j k) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := step_M3 u M hM μ hμ i
  filter_upwards [step_M10 u M hM μ hμ p₁ hp₁ Ω P play hplay i] with ω hω
  apply Filter.Tendsto.comp (g := fun t : ℕ => regretR u (hist play t ω) i j k) _
    (tendsto_add_atTop_nat 1)
  apply interpolate (fun n => tSeq (n+1)) _ C (checkpoint_atTop.comp (tendsto_add_atTop_nat 1))
    (checkpoint_ratio.comp (tendsto_add_atTop_nat 1)) (coordinate_limit u play ω i j k hω)
  intro a v ha hv
  exact hC a v ha hv (hist play (a+v) ω) j k
