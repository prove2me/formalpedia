-- Prove2me | solution 1 for TeschlODE.LocalBehavior.HG.global_conjugacy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:32:33.885641+00:00
-- url     : https://prove2.me/submissions/b257da0a-9e98-4e12-b6f0-652815118916

import Theorems.hex_23.hex_ab.Thm_TeschlODE_LocalBehavior_HG_conjugacy_contraction

namespace HGScratch

open NormedSpace Filter Topology Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem flow_add (F : E → E) (K : ℝ≥0) (hF : LipschitzWith K F) (ψ : ℝ → E → E)
    (hψ0 : ∀ x, ψ 0 x = x) (hψ : ∀ x t, HasDerivAt (fun s => ψ s x) (F (ψ t x)) t)
    (s t : ℝ) (x : E) : ψ (s + t) x = ψ s (ψ t x) := by
  have h := ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ) (K := K)
    (f := fun s => ψ (s + t) x) (g := fun s => ψ s (ψ t x)) (t₀ := 0)
    (fun _ => hF.lipschitzOnWith)
    (fun r => ⟨(hψ x (r + t)).comp_add_const r t, trivial⟩)
    (fun r => ⟨hψ (ψ t x) r, trivial⟩) (by simp [hψ0])
  exact congrFun h s

theorem flow_dist_le (F : E → E) (K : ℝ≥0) (hF : LipschitzWith K F) (ψ : ℝ → E → E)
    (hψ : ∀ x t, HasDerivAt (fun s => ψ s x) (F (ψ t x)) t) (hψ0 : ∀ x, ψ 0 x = x)
    (t : ℝ) (ht : 0 ≤ t) (x y : E) : dist (ψ t x) (ψ t y) ≤ dist x y * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => F) (K := K) (a := 0) (b := t)
    (f := fun s => ψ s x) (g := fun s => ψ s y) (δ := dist x y) (fun _ => hF)
    (fun s _ => (hψ x s).continuousAt.continuousWithinAt)
    (fun s _ => (hψ x s).hasDerivWithinAt)
    (fun s _ => (hψ y s).continuousAt.continuousWithinAt)
    (fun s _ => (hψ y s).hasDerivWithinAt) (by simp [hψ0]) t ⟨ht, le_rfl⟩
  simpa using this

theorem flow_dist_le_neg (F : E → E) (K : ℝ≥0) (hF : LipschitzWith K F) (ψ : ℝ → E → E)
    (hψ : ∀ x t, HasDerivAt (fun s => ψ s x) (F (ψ t x)) t) (hψ0 : ∀ x, ψ 0 x = x)
    (t : ℝ) (ht : 0 ≤ t) (x y : E) :
    dist (ψ (-t) x) (ψ (-t) y) ≤ dist x y * Real.exp (K * t) := by
  have hF' : LipschitzWith K (fun z => -F z) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_neg_neg]; exact hF.dist_le_mul a b
  have hψ' : ∀ x t, HasDerivAt (fun s => ψ (-s) x) (-F (ψ (-t) x)) t := by
    intro x t
    have := (hψ x (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this
  exact flow_dist_le (fun z => -F z) K hF' (fun s x => ψ (-s) x) hψ' (by simpa using hψ0) t ht x y

theorem flow_continuous (F : E → E) (K : ℝ≥0) (hF : LipschitzWith K F) (ψ : ℝ → E → E)
    (hψ : ∀ x t, HasDerivAt (fun s => ψ s x) (F (ψ t x)) t) (hψ0 : ∀ x, ψ 0 x = x)
    (t : ℝ) : Continuous (ψ t) := by
  rcases le_total 0 t with ht | ht
  · have : LipschitzWith (Real.toNNReal (Real.exp (K * t))) (ψ t) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
        exact flow_dist_le F K hF ψ hψ hψ0 t ht x y
    exact this.continuous
  · have : LipschitzWith (Real.toNNReal (Real.exp (K * (-t)))) (ψ t) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
        have := flow_dist_le_neg F K hF ψ hψ hψ0 (-t) (by linarith) x y
        simpa using this
    exact this.continuous

theorem gronwallBound_zero_le (K ε x : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with h | h
  · subst h; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 h.ne']; dsimp only; rw [zero_mul, zero_add]
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (K * x)]
    calc ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hε hK)
      _ = ε * x * Real.exp (K * x) := by field_simp

theorem hasDerivAt_exp_apply (A : E →L[ℝ] E) (x : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) x) (A (exp (s • A) x)) s := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
  have := (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt s h
  simpa [Function.comp_def, mul_apply_eq_comp] using this

theorem flow_sub_exp_le (A : E →L[ℝ] E) (g : E → E) (M : ℝ) (hM : 0 ≤ M) (hg : ∀ x, ‖g x‖ ≤ M)
    (ψ : ℝ → E → E) (hψ0 : ∀ x, ψ 0 x = x)
    (hψ : ∀ x t, HasDerivAt (fun s => ψ s x) (A (ψ t x) + g (ψ t x)) t)
    (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ‖ψ t x - exp (t • A) x‖ ≤ M * t * Real.exp (‖A‖ * t) := by
  have hd : ∀ s, HasDerivAt (fun s => ψ s x - exp (s • A) x)
      (A (ψ s x - exp (s • A) x) + g (ψ s x)) s := by
    intro s
    have := (hψ x s).sub (hasDerivAt_exp_apply A x s)
    exact this.congr_deriv (by rw [map_sub]; abel)
  have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := ‖A‖) (ε := M) (a := 0) (b := t)
    (f := fun s => ψ s x - exp (s • A) x)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    (by simp [hψ0]) (fun s _ => (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) (hg _)))
    t ⟨ht, le_rfl⟩
  rw [sub_zero] at this
  exact this.trans (gronwallBound_zero_le _ _ _ (norm_nonneg _) hM ht)

theorem flow_sub_exp_lip (A : E →L[ℝ] E) (g : E → E) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ∀ x y, ‖g x - g y‖ ≤ ε * ‖x - y‖) (K : ℝ≥0) (hK : LipschitzWith K (fun z => A z + g z))
    (ψ : ℝ → E → E) (hψ0 : ∀ x, ψ 0 x = x)
    (hψ : ∀ x t, HasDerivAt (fun s => ψ s x) (A (ψ t x) + g (ψ t x)) t)
    (t : ℝ) (ht : 0 ≤ t) (x y : E) :
    ‖(ψ t x - exp (t • A) x) - (ψ t y - exp (t • A) y)‖ ≤
      ε * Real.exp (K * t) * ‖x - y‖ * t * Real.exp (‖A‖ * t) := by
  set c := ε * Real.exp (K * t) * ‖x - y‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hd : ∀ s, HasDerivAt (fun s => (ψ s x - exp (s • A) x) - (ψ s y - exp (s • A) y))
      (A ((ψ s x - exp (s • A) x) - (ψ s y - exp (s • A) y)) + (g (ψ s x) - g (ψ s y))) s := by
    intro s
    have := ((hψ x s).sub (hasDerivAt_exp_apply A x s)).sub
      ((hψ y s).sub (hasDerivAt_exp_apply A y s))
    exact this.congr_deriv (by simp only [map_sub]; abel)
  have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := ‖A‖) (ε := c) (a := 0)
    (b := t) (f := fun s => (ψ s x - exp (s • A) x) - (ψ s y - exp (s • A) y))
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    (by simp [hψ0]) ?_ t ⟨ht, le_rfl⟩
  · rw [sub_zero] at this
    exact this.trans (gronwallBound_zero_le _ _ _ (norm_nonneg _) hc0 ht)
  · intro s hs
    refine (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) ?_)
    refine (hg _ _).trans ?_
    have h1 := flow_dist_le (fun z => A z + g z) K hK ψ hψ hψ0 s hs.1 x y
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : Real.exp (K * s) ≤ Real.exp (K * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2.le K.2)
    calc ε * ‖ψ s x - ψ s y‖ ≤ ε * (‖x - y‖ * Real.exp (K * s)) :=
          mul_le_mul_of_nonneg_left h1 hε
      _ ≤ ε * (‖x - y‖ * Real.exp (K * t)) := by gcongr
      _ = c := by rw [hc]; ring

theorem expA_add (A : E →L[ℝ] E) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  rw [add_smul]
  exact exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl A).smul_left s |>.smul_right t)
    ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)

theorem expA_add_apply (A : E →L[ℝ] E) (s t : ℝ) (x : E) :
    exp ((s + t) • A) x = exp (s • A) (exp (t • A) x) := by
  rw [expA_add]; rfl

theorem expA_zero_apply (A : E →L[ℝ] E) (x : E) : exp ((0 : ℝ) • A) x = x := by
  rw [zero_smul, exp_zero]; rfl

theorem expA_comm_apply (A : E →L[ℝ] E) (s t : ℝ) (x : E) :
    exp (s • A) (exp (t • A) x) = exp (t • A) (exp (s • A) x) := by
  rw [← expA_add_apply, ← expA_add_apply, add_comm]

theorem expA_neg_apply (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    exp ((-t) • A) (exp (t • A) x) = x := by
  rw [← expA_add_apply, neg_add_cancel, expA_zero_apply]

theorem expA_neg_apply' (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    exp (t • A) (exp ((-t) • A) x) = x := by
  rw [← expA_add_apply, add_neg_cancel, expA_zero_apply]

end HGScratch

open scoped NNReal in
open HGScratch BoundedContinuousFunction NormedSpace Filter Topology Set in
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A P : E →L[ℝ] E) (τ : ℝ) (hτ : 0 < τ)
    (hPP : ∀ v, P (P v) = P v) (hPA : ∀ v, P (A v) = A (P v))
    (hs : ∀ v, ‖exp (τ • A) (P v)‖ ≤ ‖v‖ / 4)
    (hu : ∀ v, ‖exp ((-τ) • A) (v - P v)‖ ≤ ‖v‖ / 4) :
    ∃ ε₀ > 0, ∃ C : ℝ, ∀ (g : E → E) (ε M : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ M →
      (∀ x y, ‖g x - g y‖ ≤ ε * ‖x - y‖) → (∀ x, ‖g x‖ ≤ M) →
      ∀ ψ : ℝ → E → E, (∀ x, ψ 0 x = x) →
        (∀ x t, HasDerivAt (fun s => ψ s x) (A (ψ t x) + g (ψ t x)) t) →
        ∃ H : E ≃ₜ E, (∀ x, ‖H x - x‖ ≤ C * M) ∧ ∀ t x, H (exp (t • A) x) = ψ t (H x) := by
  set a := ‖A‖ with ha
  set p := ‖P‖ with hp
  have ha0 : 0 ≤ a := norm_nonneg _
  have hp0 : 0 ≤ p := norm_nonneg _
  set ε₀ := min 1 (1 / (8 * (p + 1) * τ * Real.exp ((2 * a + 1) * τ))) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min one_pos (by positivity)
  refine ⟨ε₀, hε₀pos, 4 * (p + 1) * (τ * Real.exp (a * τ)), ?_⟩
  intro g ε M hε hεε₀ hM hg hgb ψ hψ0 hψ
  -- basic constants
  have hε1 : ε ≤ 1 := hεε₀.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (8 * (p + 1) * τ * Real.exp ((2 * a + 1) * τ)) := hεε₀.trans (min_le_right _ _)
  set K : ℝ≥0 := ⟨a + ε, by positivity⟩ with hKdef
  have hKval : (K : ℝ) = a + ε := rfl
  have hK : LipschitzWith K (fun z => A z + g z) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, show A x + g x - (A y + g y) = A (x - y) + (g x - g y) by
      rw [map_sub]; abel]
    calc ‖A (x - y) + (g x - g y)‖ ≤ ‖A (x - y)‖ + ‖g x - g y‖ := norm_add_le _ _
      _ ≤ a * ‖x - y‖ + ε * ‖x - y‖ := add_le_add (A.le_opNorm _) (hg x y)
      _ = (K : ℝ) * ‖x - y‖ := by rw [hKval]; ring
  have hψc : ∀ t, Continuous (ψ t) := flow_continuous _ K hK ψ hψ hψ0
  have hfl : ∀ s t x, ψ (s + t) x = ψ s (ψ t x) := flow_add _ K hK ψ hψ0 hψ
  set T : E →L[ℝ] E := exp (τ • A) with hT
  set Ti : E →L[ℝ] E := exp ((-τ) • A) with hTi
  have hTTi : ∀ v, T (Ti v) = v := expA_neg_apply' A τ
  have hTiT : ∀ v, Ti (T v) = v := expA_neg_apply A τ
  have hcommPA : Commute P A := by
    ext v; exact hPA v
  have hPexp : ∀ (t : ℝ) v, P (exp (t • A) v) = exp (t • A) (P v) := by
    intro t v
    have := (hcommPA.smul_right t).exp_right
    exact congrArg (fun L : E →L[ℝ] E => L v) this.eq
  have hPT : ∀ v, P (T v) = T (P v) := hPexp τ
  have hTP : ∀ v, ‖T (P v)‖ ≤ (1 / 4) * ‖v‖ := fun v => by linarith [hs v]
  have hTQ : ∀ v, ‖Ti (v - P v)‖ ≤ (1 / 4) * ‖v‖ := fun v => by linarith [hu v]
  have hPn : ∀ v, ‖P v‖ ≤ p * ‖v‖ := fun v => P.le_opNorm v
  -- the perturbation of the time-τ map
  set G : E → E := fun x => ψ τ x - T x with hG
  have hψτ : ∀ x, T x + G x = ψ τ x := fun x => by simp [hG]
  have hGc : Continuous G := (hψc τ).sub T.continuous
  set M1 := M * τ * Real.exp (a * τ) with hM1
  have hM10 : 0 ≤ M1 := by positivity
  have hGb : ∀ x, ‖G x‖ ≤ M1 := fun x =>
    flow_sub_exp_le A g M hM hgb ψ hψ0 hψ τ hτ.le x
  set δ := ε * Real.exp (K * τ) * τ * Real.exp (a * τ) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hGl : ∀ x y, ‖G x - G y‖ ≤ δ * ‖x - y‖ := by
    intro x y
    have := flow_sub_exp_lip A g ε hε hg K hK ψ hψ0 hψ τ hτ.le x y
    calc ‖G x - G y‖ = ‖(ψ τ x - exp (τ • A) x) - (ψ τ y - exp (τ • A) y)‖ := rfl
      _ ≤ _ := this
      _ = δ * ‖x - y‖ := by rw [hδ]; ring
  have hδsmall : δ * (p + 1) ≤ 1 / 8 := by
    have hKτ : Real.exp (K * τ) ≤ Real.exp ((a + 1) * τ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by rw [hKval]; linarith) hτ.le)
    have e2 : Real.exp ((a + 1) * τ) * Real.exp (a * τ) = Real.exp ((2 * a + 1) * τ) := by
      rw [← Real.exp_add]; ring_nf
    have hpos : 0 < 8 * (p + 1) * τ * Real.exp ((2 * a + 1) * τ) := by positivity
    calc δ * (p + 1) = ε * (Real.exp (K * τ) * Real.exp (a * τ)) * τ * (p + 1) := by
          rw [hδ]; ring
      _ ≤ (1 / (8 * (p + 1) * τ * Real.exp ((2 * a + 1) * τ))) *
            (Real.exp ((a + 1) * τ) * Real.exp (a * τ)) * τ * (p + 1) := by gcongr
      _ = 1 / 8 := by rw [e2]; field_simp
  have hκ : 2 * (1 / 4 : ℝ) + δ * (p + 1 / 4) ≤ 5 / 8 := by nlinarith
  have hκ0 : 2 * (1 / 4 : ℝ) + 0 * (p + 1 / 4) < 1 := by norm_num
  have hFi1 : ∀ x, Ti (T x + (fun _ => (0 : E)) x) = x := fun x => by simp [hTiT]
  have hFi2 : ∀ y, T (Ti y) + (fun _ => (0 : E)) (Ti y) = y := fun y => by simp [hTTi]
  have hFi3 : ∀ x, ψ (-τ) (T x + G x) = x := fun x => by
    rw [hψτ, ← hfl, neg_add_cancel, hψ0]
  have hFi4 : ∀ y, T (ψ (-τ) y) + G (ψ (-τ) y) = y := fun y => by
    rw [hψτ, ← hfl, add_neg_cancel, hψ0]
  -- Step 1: conjugacy of T to ψ τ
  obtain ⟨h, heq1, hbd1, huniq1⟩ := TeschlODE.LocalBehavior.HG.conjugacy_contraction T Ti P
    hTTi hTiT hPP hPT (1 / 4) p δ M1 0 (by norm_num) hp0 hδ0 hM10 le_rfl hTP hTQ hPn G
    (fun _ => 0) Ti hGl hGb continuous_const (fun _ => by simp) Ti.continuous hFi1 hFi2
    (by linarith)
  have heq1' : ∀ x, T x + h (T x) = ψ τ (x + h x) := fun x => by
    have := heq1 x; simp only [add_zero] at this; rw [this, hψτ]
  -- Step 2: the conjugacy holds for all t ≥ 0
  have step2 : ∀ t, 0 ≤ t → ∀ z, ψ t (z + h z) = exp (t • A) z + h (exp (t • A) z) := by
    intro t ht
    set St : E →L[ℝ] E := exp ((-t) • A)
    let kf : E → E := fun x => ψ t (St x + h (St x)) - x
    have kc : Continuous kf :=
      ((hψc t).comp (St.continuous.add (h.continuous.comp St.continuous))).sub continuous_id
    have kb : ∀ x, ‖kf x‖ ≤ ‖exp (t • A)‖ * ‖h‖ + M * t * Real.exp (a * t) := by
      intro x
      have e : kf x = exp (t • A) (h (St x)) + (ψ t (St x + h (St x)) -
          exp (t • A) (St x + h (St x))) := by
        simp only [kf, map_add, St, expA_neg_apply']; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((exp (t • A)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm _) (norm_nonneg _))
      · exact flow_sub_exp_le A g M hM hgb ψ hψ0 hψ t ht _
    let k : E →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup kf kc _ kb
    have hk : ∀ x, k x = kf x := fun x => rfl
    have keq : ∀ x, (T x + (fun _ => (0 : E)) x) + k (T x + (fun _ => (0 : E)) x) =
        T (x + k x) + G (x + k x) := by
      intro x
      simp only [add_zero, hk, kf]
      have e1 : St (T x) = T (St x) := expA_comm_apply A (-t) τ x
      rw [e1, heq1', hψτ, show x + (ψ t (St x + h (St x)) - x) = ψ t (St x + h (St x)) by abel,
        ← hfl, ← hfl, add_sub_cancel, add_comm t τ]
    have := huniq1 k keq
    intro z
    have h2 := congrArg (fun f : E →ᵇ E => f (exp (t • A) z)) this
    simp only [hk, kf, St, expA_neg_apply] at h2
    rw [← h2]; abel
  have step2' : ∀ t z, ψ t (z + h z) = exp (t • A) z + h (exp (t • A) z) := by
    intro t z
    rcases le_total 0 t with ht | ht
    · exact step2 t ht z
    · have := step2 (-t) (by linarith) (exp (t • A) z)
      rw [expA_neg_apply] at this
      rw [← this, ← hfl, add_neg_cancel, hψ0]
  -- Step 3: the inverse conjugacy
  obtain ⟨k, heq2, -, -⟩ := TeschlODE.LocalBehavior.HG.conjugacy_contraction T Ti P
    hTTi hTiT hPP hPT (1 / 4) p 0 0 M1 (by norm_num) hp0 le_rfl le_rfl hM10 hTP hTQ hPn
    (fun _ => 0) G (ψ (-τ)) (fun _ _ => by simp) (fun _ => by simp) hGc hGb (hψc _) hFi3 hFi4
    hκ0
  have heq2' : ∀ x, ψ τ x + k (ψ τ x) = T (x + k x) := fun x => by
    have := heq2 x; simp only [add_zero, hψτ] at this; exact this
  -- Step 4: k ∘ h is trivial
  obtain ⟨z0, -, -, huniq3⟩ := TeschlODE.LocalBehavior.HG.conjugacy_contraction T Ti P
    hTTi hTiT hPP hPT (1 / 4) p 0 0 0 (by norm_num) hp0 le_rfl le_rfl le_rfl hTP hTQ hPn
    (fun _ => 0) (fun _ => 0) Ti (fun _ _ => by simp) (fun _ => by simp) continuous_const
    (fun _ => by simp) Ti.continuous hFi1 hFi2 hκ0
  let mf : E → E := fun x => h x + k (x + h x)
  have mc : Continuous mf := h.continuous.add (k.continuous.comp (continuous_id.add h.continuous))
  have mb : ∀ x, ‖mf x‖ ≤ ‖h‖ + ‖k‖ := fun x =>
    (norm_add_le _ _).trans (add_le_add (h.norm_coe_le_norm _) (k.norm_coe_le_norm _))
  let m : E →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup mf mc _ mb
  have hm : ∀ x, m x = mf x := fun x => rfl
  have m0 : m = z0 := huniq3 m (fun x => by
    simp only [add_zero, hm, mf]
    rw [← add_assoc, heq1', heq2']; congr 1; abel)
  have z00 : (0 : E →ᵇ E) = z0 := huniq3 0 (fun x => by simp)
  have hleft : ∀ x, (x + h x) + k (x + h x) = x := by
    intro x
    have := congrArg (fun f : E →ᵇ E => f x) (m0.trans z00.symm)
    simp only [hm, mf, BoundedContinuousFunction.coe_zero, Pi.zero_apply] at this
    rw [add_assoc, this, add_zero]
  -- Step 5: h ∘ k is trivial
  obtain ⟨z1, -, -, huniq4⟩ := TeschlODE.LocalBehavior.HG.conjugacy_contraction T Ti P
    hTTi hTiT hPP hPT (1 / 4) p δ M1 M1 (by norm_num) hp0 hδ0 hM10 hM10 hTP hTQ hPn
    G G (ψ (-τ)) hGl hGb hGc hGb (hψc _) hFi3 hFi4 (by linarith)
  let m2f : E → E := fun x => k x + h (x + k x)
  have m2c : Continuous m2f :=
    k.continuous.add (h.continuous.comp (continuous_id.add k.continuous))
  have m2b : ∀ x, ‖m2f x‖ ≤ ‖k‖ + ‖h‖ := fun x =>
    (norm_add_le _ _).trans (add_le_add (k.norm_coe_le_norm _) (h.norm_coe_le_norm _))
  let m2 : E →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup m2f m2c _ m2b
  have hm2 : ∀ x, m2 x = m2f x := fun x => rfl
  have m20 : m2 = z1 := huniq4 m2 (fun x => by
    simp only [hm2, m2f, hψτ]
    rw [← add_assoc, heq2', heq1', add_assoc])
  have z10 : (0 : E →ᵇ E) = z1 := huniq4 0 (fun x => by simp [hψτ])
  have hright : ∀ x, (x + k x) + h (x + k x) = x := by
    intro x
    have := congrArg (fun f : E →ᵇ E => f x) (m20.trans z10.symm)
    simp only [hm2, m2f, BoundedContinuousFunction.coe_zero, Pi.zero_apply] at this
    rw [add_assoc, this, add_zero]
  -- Step 6: assemble the homeomorphism
  let H : E ≃ₜ E :=
    { toFun := fun x => x + h x
      invFun := fun x => x + k x
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuous_id.add h.continuous
      continuous_invFun := continuous_id.add k.continuous }
  refine ⟨H, fun x => ?_, fun t x => ?_⟩
  · show ‖x + h x - x‖ ≤ _
    rw [add_sub_cancel_left]
    refine (hbd1 x).trans ?_
    have h1 : 3 / 8 ≤ 1 - (2 * (1 / 4) + δ * (p + 1 / 4)) := by linarith
    rw [div_le_iff₀ (by linarith), add_zero]
    have : (p + 1 / 4) * M1 ≤ 4 * (p + 1) * (τ * Real.exp (a * τ)) * M * (3 / 8) := by
      rw [hM1]; nlinarith [Real.exp_pos (a * τ), mul_nonneg hM hτ.le,
        mul_nonneg (mul_nonneg hM hτ.le) (Real.exp_pos (a * τ)).le]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 4 * (p + 1)) (mul_nonneg hτ.le
      (Real.exp_pos (a * τ)).le)) hM]
  · show exp (t • A) x + h (exp (t • A) x) = ψ t (x + h x)
    rw [step2']

