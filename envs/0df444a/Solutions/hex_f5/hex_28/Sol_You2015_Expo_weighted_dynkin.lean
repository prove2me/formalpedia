-- Prove2me | solution 1 for You2015.Expo.weighted_dynkin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:14:49.385309+00:00
-- url     : https://prove2.me/submissions/89d343a7-c6b1-422d-8bd7-b314ace69148

import Mathlib
import Definitions.hex_37.hex_b8.Def_You2015_Asymp_Lib_Hinf
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo.WD
open You2015.Shared

theorem wd_C21 {n N : ℕ}
    {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
    {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hU : You2015.Expo.C21 U Ut Ux Uxx) (γ : ℝ) :
    You2015.Asymp.C21 (fun x i t => Real.exp (γ * t) * U x i t)
      (fun x i t => γ * Real.exp (γ * t) * U x i t + Real.exp (γ * t) * Ut x i t)
      (fun x i t => Real.exp (γ * t) • Ux x i t)
      (fun x i t => Real.exp (γ * t) • Uxx x i t) where
  nonneg x i t := mul_nonneg (Real.exp_pos _).le (hU.nonneg x i t)
  hasFDerivAt_x x i t := (hU.hasFDerivAt_x x i t).const_mul _
  hasFDerivAt_xx x i t := (hU.hasFDerivAt_xx x i t).const_smul (Real.exp (γ * t))
  hasDerivWithinAt_t x i t := by
    have h1 : HasDerivWithinAt (fun s : ℝ => Real.exp (γ * s)) (Real.exp (γ * t) * γ)
        (Set.Ici 0) (t : ℝ) := by
      have := ((hasDerivAt_id (t : ℝ)).const_mul γ).exp
      simpa using this.hasDerivWithinAt
    have h2 := h1.mul (hU.hasDerivWithinAt_t x i t)
    have h3 : HasDerivWithinAt (fun s : ℝ => Real.exp (γ * (s.toNNReal : ℝ)) * U x i s.toNNReal)
        (Real.exp (γ * t) * γ * U x i (t : ℝ).toNNReal + Real.exp (γ * t) * Ut x i t)
        (Set.Ici 0) (t : ℝ) := by
      refine h2.congr (fun s hs => ?_) (by simp)
      simp only [Set.mem_Ici] at hs
      simp [Real.coe_toNNReal _ hs]
    convert h3 using 1
    simp only [Real.toNNReal_coe]
    ring
  cont_U i := by
    have := hU.cont_U i
    fun_prop
  cont_Ut i := by
    have := hU.cont_U i
    have := hU.cont_Ut i
    fun_prop
  cont_Ux i := by
    have := hU.cont_Ux i
    exact (Real.continuous_exp.comp (continuous_const.mul
      (NNReal.continuous_coe.comp continuous_snd))).smul this
  cont_Uxx i := by
    have := hU.cont_Uxx i
    exact (Real.continuous_exp.comp (continuous_const.mul
      (NNReal.continuous_coe.comp continuous_snd))).smul this


theorem wd_LUs {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
    {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (γ : ℝ) (v : ℝ≥0) (ω : Ω) :
    You2015.Asymp.Lib.LUs Γ S f u g τ x (fun x i t => Real.exp (γ * t) * U x i t)
      (fun x i t => γ * Real.exp (γ * t) * U x i t + Real.exp (γ * t) * Ut x i t)
      (fun x i t => Real.exp (γ * t) • Ux x i t)
      (fun x i t => Real.exp (γ * t) • Uxx x i t) v ω
    = Real.exp (γ * v) * (γ * U (x v ω) (S.r v ω) v
        + You2015.Asymp.Lib.LUs Γ S f u g τ x U Ut Ux Uxx v ω) := by
  simp only [You2015.Asymp.Lib.LUs, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [mul_left_comm _ (Real.exp (γ * (v : ℝ)))]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

end You2015.Expo.WD

open You2015.Expo You2015.Shared You2015.Asymp.Lib

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (c₁ c₂ : ℝ) (h41 : Assumption41 U c₁ c₂)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x)
    (γ : ℝ) (hγ : 0 ≤ γ) (T : ℝ≥0) :
    ENNReal.ofReal (Real.exp (γ * T)) * ∫⁻ ω, ENNReal.ofReal (U (x T ω) (S.r T ω) T) ∂P
      + ENNReal.ofReal lam₂ * ∫⁻ v in Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (Real.exp (γ * v)) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
    ≤ ENNReal.ofReal (U x₀ r₀ 0)
      + ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) *
          (ENNReal.ofReal (γ * c₂) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
            + ENNReal.ofReal (K₃ ^ 2 / (4 * lam₁)) *
              ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P) := by
  obtain ⟨J, hJ⟩ := isSol_of_solves hx
  obtain ⟨hl1, hl2, h3⟩ := h31
  have hc2 : 0 < c₂ := h41.2.1
  set c : ℝ := K₃ ^ 2 / (4 * lam₁) with hc
  have hc0 : 0 ≤ c := by positivity
  have hγc : 0 ≤ γ * c₂ := mul_nonneg hγ hc2.le
  have hW := You2015.Expo.WD.wd_C21 hU γ
  have hxm := hinf_measurable_x hJ.prog
  have hxδm : Measurable (fun z : ℝ≥0 × Ω => x (delta τ z.1) z.2) :=
    hxm.comp (((hinf_measurable_delta τ).comp measurable_fst).prodMk measurable_snd)
  have hem : Measurable (fun z : ℝ≥0 × Ω => Real.exp (γ * (z.1 : ℝ))) :=
    ((measurable_coe_nnreal_real.comp measurable_fst).const_mul γ).exp
  set p : ℝ≥0 → Ω → ℝ := fun v ω =>
    Real.exp (γ * v) * (γ * c₂ * ‖x v ω‖ ^ 2 + c * ‖x v ω - x (delta τ v) ω‖ ^ 2) with hp
  set q : ℝ≥0 → Ω → ℝ := fun v ω => lam₂ * (Real.exp (γ * v) * ‖x v ω‖ ^ 2) with hq
  have hpm : Measurable (fun z : ℝ≥0 × Ω => p z.1 z.2) :=
    hem.mul ((measurable_const.mul (hxm.norm.pow_const 2)).add
      (measurable_const.mul ((hxm.sub hxδm).norm.pow_const 2)))
  have hqm : Measurable (fun z : ℝ≥0 × Ω => q z.1 z.2) :=
    measurable_const.mul (hem.mul (hxm.norm.pow_const 2))
  have hp0 : ∀ v ω, 0 ≤ p v ω := fun v ω =>
    mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hγc (sq_nonneg _))
      (mul_nonneg hc0 (sq_nonneg _)))
  have hq0 : ∀ v ω, 0 ≤ q v ω := fun v ω =>
    mul_nonneg hl2.le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hpq : ∀ v ω, LUs Γ S f u g τ x (fun x i t => Real.exp (γ * t) * U x i t)
      (fun x i t => γ * Real.exp (γ * t) * U x i t + Real.exp (γ * t) * Ut x i t)
      (fun x i t => Real.exp (γ * t) • Ux x i t)
      (fun x i t => Real.exp (γ * t) • Uxx x i t) v ω ≤ p v ω - q v ω := by
    intro v ω
    rw [You2015.Expo.WD.wd_LUs]
    have h1 := hinf_LUs_le (S := S) (f := f) (g := g) (τ := τ) (x := x) h22 ⟨hl1, hl2, h3⟩ v ω
    have h2 : U (x v ω) (S.r v ω) v ≤ c₂ * ‖x v ω‖ ^ 2 := (h41.2.2 _ _ _).2
    have h2' : γ * U (x v ω) (S.r v ω) v ≤ γ * (c₂ * ‖x v ω‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hγ
    have e : p v ω - q v ω = Real.exp (γ * v) * (γ * (c₂ * ‖x v ω‖ ^ 2)
        + (c * ‖x v ω - x (delta τ v) ω‖ ^ 2 - lam₂ * ‖x v ω‖ ^ 2)) := by
      simp only [hp, hq]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  set Rk : ℕ → ℝ≥0 := fun k => ‖x₀‖₊ + 1 + k with hRk
  have hRk_gt : ∀ k, ‖x₀‖ < Rk k := by
    intro k
    have : (‖x₀‖₊ : ℝ) < ‖x₀‖₊ + 1 + k := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    simpa [hRk] using this
  set σ : ℕ → Ω → ℝ≥0 := fun k => hitT x (Rk k) T with hσdef
  have hσs : ∀ k, IsStop S.𝓕 (σ k) := fun k => hitT_isStop hJ (Rk k) T
  have hσm : ∀ k, Measurable (σ k) := fun k => hinf_isStop_measurable (hσs k)
  have hσmono : ∀ k k', k ≤ k' → ∀ ω, σ k ω ≤ σ k' ω := by
    intro k k' h ω
    apply hinf_hitT_mono
    simp only [hRk]; gcongr
  set Pfull : ℝ≥0∞ := ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) T, ENNReal.ofReal (p v.toNNReal ω) ∂volume ∂P
    with hPfull
  set Qk : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ k ω), ENNReal.ofReal (q v.toNNReal ω) ∂volume ∂P with hQk
  set fk : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (Real.exp (γ * (σ k ω : ℝ)) *
    U (x (σ k ω) ω) (S.r (σ k ω) ω) (σ k ω)) with hfk
  have stepB : ∀ k, ∫⁻ ω, fk k ω ∂P + Qk k ≤ ENNReal.ofReal (U x₀ r₀ 0) + Pfull := by
    intro k
    have hRb := hitT_bound hJ (hRk_gt k) T
    have hpb : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ v < σ k ω, p v ω ≤ C := by
      refine ⟨Real.exp (γ * T) * (γ * c₂ * (Rk k : ℝ) ^ 2 + c * (2 * Rk k) ^ 2), ?_⟩
      filter_upwards [hRb] with ω hω v hv
      have h1 := hω v hv.le
      have h2 := hω (delta τ v) ((hinf_delta_le v).trans hv.le)
      have h3 : ‖x v ω - x (delta τ v) ω‖ ≤ 2 * Rk k := by
        calc _ ≤ ‖x v ω‖ + ‖x (delta τ v) ω‖ := norm_sub_le _ _
          _ ≤ 2 * Rk k := by linarith
      have hvT : (v : ℝ) ≤ T := by exact_mod_cast hv.le.trans (hitT_le _ T ω)
      have he : Real.exp (γ * v) ≤ Real.exp (γ * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hvT hγ)
      simp only [hp]
      apply mul_le_mul he _ (add_nonneg (mul_nonneg hγc (sq_nonneg _))
        (mul_nonneg hc0 (sq_nonneg _))) (Real.exp_pos _).le
      gcongr
    have hD := dynkin_le hΓ h21 h22 hW hτ hJ (hσs k) (fun ω => hitT_le _ T ω) hRb
      hpm hqm hp0 hq0 hpb (Filter.Eventually.of_forall fun ω v _ => hpq v ω)
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul] at hD
    refine hD.trans (add_le_add le_rfl ?_)
    apply lintegral_mono
    intro ω
    apply lintegral_mono_set
    apply Set.Ico_subset_Ico_right
    exact_mod_cast hitT_le _ T ω
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (γ * T) * U (x T ω) (S.r T ω) T) with hF
  have hUm : Measurable (fun ω => U (x T ω) (S.r T ω) T) := by
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin n) × Fin N => U z.1 z.2 T) :=
      measurable_from_prod_countable_left (fun i =>
        ((hU.cont_U i).comp (continuous_id.prodMk continuous_const)).measurable)
    exact hm.comp ((hxm.comp (measurable_const.prodMk measurable_id)).prodMk
      ((S.markov.adapted T).mono (S.𝓕.le T) le_rfl))
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (measurable_const.mul hUm)
  set A : ℕ → Set Ω := fun k => {ω | σ k ω = T} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_eq_fun (hσm k) measurable_const
  have hAmono : ∀ k k', k ≤ k' → A k ⊆ A k' := by
    intro k k' h ω hω
    simp only [hA, Set.mem_setOf_eq] at hω ⊢
    exact le_antisymm (hitT_le _ T ω) (hω ▸ hσmono k k' h ω)
  set gk : ℕ → Ω → ℝ≥0∞ := fun k => (A k).indicator F with hgk
  have hgle : ∀ k ω, gk k ω ≤ fk k ω := by
    intro k ω
    by_cases h : ω ∈ A k
    · simp only [hgk, Set.indicator_of_mem h, hF, hfk]
      have h' : σ k ω = T := h
      rw [h']
    · simp only [hgk, Set.indicator_of_notMem h]; exact zero_le
  have hgmono : Monotone gk := fun k k' h =>
    Set.indicator_le_indicator_of_subset (hAmono k k' h) (fun _ => zero_le)
  have hgm : ∀ k, Measurable (gk k) := fun k => hFm.indicator (hAm k)
  have hev := hitT_eventually hJ T
  have hF_le : ∫⁻ ω, F ω ∂P ≤ ⨆ k, ∫⁻ ω, gk k ω ∂P := by
    rw [← lintegral_iSup hgm hgmono]
    apply lintegral_mono_ae
    filter_upwards [hev] with ω hω
    obtain ⟨R₀, hR₀⟩ := hω
    have hge : R₀ ≤ Rk ⌈R₀⌉₊ := by
      calc R₀ ≤ (⌈R₀⌉₊ : ℝ≥0) := Nat.le_ceil R₀
        _ ≤ _ := by simp only [hRk]; exact le_add_self
    have hmem : ω ∈ A ⌈R₀⌉₊ := hR₀ _ hge
    exact le_iSup_of_le ⌈R₀⌉₊ (le_of_eq (Set.indicator_of_mem hmem _).symm)
  set G : ℝ → Ω → ℝ≥0∞ := fun v ω => ENNReal.ofReal (q v.toNNReal ω) with hG
  have hGm : Measurable (fun z : ℝ × Ω => G z.1 z.2) :=
    ENNReal.measurable_ofReal.comp
      (hqm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  set Qfull : ℝ≥0∞ := ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) T, G v ω ∂volume ∂P with hQfull
  have hQmono : Monotone Qk := by
    intro k k' h
    apply lintegral_mono; intro ω
    apply lintegral_mono_set
    apply Set.Ico_subset_Ico_right
    exact_mod_cast hσmono k k' h ω
  have hQ_le : Qfull ≤ ⨆ k, Qk k := by
    have hmk : ∀ k, Measurable (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) (σ k ω), G v ω) :=
      fun k => hinf_meas_stopInt hGm (hσm k)
    have hmono' : Monotone (fun k ω => ∫⁻ v in Set.Ico (0 : ℝ) (σ k ω), G v ω) := by
      intro k k' h ω
      apply lintegral_mono_set
      apply Set.Ico_subset_Ico_right
      exact_mod_cast hσmono k k' h ω
    calc Qfull ≤ ∫⁻ ω, (⨆ k, ∫⁻ v in Set.Ico (0 : ℝ) (σ k ω), G v ω) ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hev] with ω hω
          obtain ⟨R₀, hR₀⟩ := hω
          have hge : R₀ ≤ Rk ⌈R₀⌉₊ := by
            calc R₀ ≤ (⌈R₀⌉₊ : ℝ≥0) := Nat.le_ceil R₀
              _ ≤ _ := by simp only [hRk]; exact le_add_self
          refine le_iSup_of_le ⌈R₀⌉₊ (le_of_eq ?_)
          have : σ ⌈R₀⌉₊ ω = T := hR₀ _ hge
          rw [this]
      _ = ⨆ k, Qk k := lintegral_iSup hmk hmono'
  have hmain : ∫⁻ ω, F ω ∂P + Qfull ≤ ENNReal.ofReal (U x₀ r₀ 0) + Pfull := by
    calc ∫⁻ ω, F ω ∂P + Qfull ≤ (⨆ k, ∫⁻ ω, gk k ω ∂P) + ⨆ k, Qk k := add_le_add hF_le hQ_le
      _ = ⨆ k, (∫⁻ ω, gk k ω ∂P + Qk k) :=
          ENNReal.iSup_add_iSup_of_monotone (fun k k' h => lintegral_mono (hgmono h)) hQmono
      _ ≤ _ := iSup_le fun k => (add_le_add (lintegral_mono (hgle k)) le_rfl).trans (stepB k)
  have hxvm : ∀ v : ℝ≥0, Measurable (fun ω => x v ω) := fun v =>
    hxm.comp (measurable_const.prodMk measurable_id)
  have hxδvm : ∀ v : ℝ≥0, Measurable (fun ω => x (delta τ v) ω) := fun v =>
    hxm.comp (measurable_const.prodMk measurable_id)
  have hFeq : ∫⁻ ω, F ω ∂P = ENNReal.ofReal (Real.exp (γ * T)) *
      ∫⁻ ω, ENNReal.ofReal (U (x T ω) (S.r T ω) T) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext ω
    simp only [hF]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hQeq : Qfull = ENNReal.ofReal lam₂ * ∫⁻ v in Set.Icc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (γ * v)) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P := by
    rw [hQfull, lintegral_lintegral_swap (f := fun ω (v : ℝ) => G v ω) (by exact (hGm.comp measurable_swap).aemeasurable),
      setLIntegral_congr Ico_ae_eq_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro v hv
    have hv' : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ hv.1
    simp only [hG, hq, hv']
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext ω
    rw [ENNReal.ofReal_mul hl2.le, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hPeq : Pfull = ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) *
      (ENNReal.ofReal (γ * c₂) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
        + ENNReal.ofReal c * ∫⁻ ω, ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P) := by
    have hPm : Measurable (fun z : Ω × ℝ => ENNReal.ofReal (p z.2.toNNReal z.1)) :=
      ENNReal.measurable_ofReal.comp
        (hpm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
    rw [hPfull, lintegral_lintegral_swap (f := fun ω (v : ℝ) => ENNReal.ofReal (p v.toNNReal ω)) (by exact hPm.aemeasurable), setLIntegral_congr Ico_ae_eq_Icc]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro v hv
    have hv' : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ hv.1
    simp only [hp, hv']
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left ((((hxvm _).enorm).pow_const 2).const_mul _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext ω
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (mul_nonneg hγc (sq_nonneg _)) (mul_nonneg hc0 (sq_nonneg _)),
      hinf_ofReal_mul_sq hγc, hinf_ofReal_mul_sq hc0]
  rw [← hFeq, ← hQeq, ← hPeq]
  exact hmain
