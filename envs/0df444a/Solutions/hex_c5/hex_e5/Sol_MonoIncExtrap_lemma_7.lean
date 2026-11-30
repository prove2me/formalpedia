-- Prove2me | solution 1 for MonoIncExtrap.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:05:11.531129+00:00
-- url     : https://prove2.me/submissions/e60c1fbb-2c16-47f5-b66e-7f9be7500d67

import Definitions.hex_df.hex_3a.Def_MonoIncExtrap_Algorithm1
import Theorems.hex_a2.hex_e0.Thm_MonoIncExtrap_lemma_3
import Theorems.hex_28.hex_a6.Thm_MonoIncExtrap_lemma_5
import Theorems.hex_a3.hex_40.Thm_MonoIncExtrap_lemma_6
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap MonoIncExtrap.Alg1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem step_bounds {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N k} (hx : IsPrefix I x γ N k) :
    ∀ i ≤ k, 0 < γ i ∧ γ i ≤ I.γ0 := by
  intro i
  induction i with
  | zero => simp [hx.γ_zero, h.γ0_pos]
  | succ i ih =>
    intro hi
    have hp := (ih (by omega)).1
    rw [hx.γ_succ i (by omega), Input.step]
    have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
    exact ⟨mul_pos hm (pow_pos h.δ_pos _),
      (mul_le_of_le_one_right hm.le (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)⟩

private theorem eta_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) : I.η < 1 / 3 := by
  have hν := h.ν_le
  have hp : 0 < 1 + I.ν := by linarith [h.ν_pos]
  have hη := (lt_div_iff₀ hp).mp h.η_lt
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]

private theorem prefix_le {n : ℕ} {I : Input (E n)} {x γ N k j}
    (h : IsPrefix I x γ N k) (hj : j ≤ k) : IsPrefix I x γ N j :=
  ⟨h.x_zero, h.x_one, h.γ_zero, fun i hi => h.least i (by omega),
    fun i hi => h.γ_succ i (by omega), fun i hi => h.x_succ i (by omega),
    fun i hi => h.no_stop i (by omega)⟩

private theorem all_mem {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N s} (hx : IsPrefix I x γ N s) :
    ∀ j ≤ s+1, x j ∈ setS B z (I.r0 z) I.ν := by
  let q := 1-2*I.ν^2
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [h.ν_le, mul_nonneg (sub_nonneg.mpr h.ν_le) (show 0 ≤ 1/2 + I.ν by linarith [h.ν_pos])]
  have hr := Real.sqrt_pos.2 hq
  have hsqrt := Real.sq_sqrt hq.le
  have hsmall : Real.sqrt q ≤ 1 := by nlinarith [show q ≤ 1 by dsimp [q]; nlinarith [sq_nonneg I.ν]]
  have hinit : I.x0 ∈ setS B z (I.r0 z) I.ν := by
    refine ⟨h.x0_mem, (le_div_iff₀ hr).2 ?_⟩
    exact mul_le_of_le_one_right (norm_nonneg _) hsmall
  intro j hj
  rcases j with _ | j
  · simpa [hx.x_zero] using hinit
  by_cases hz : j = 0
  · simpa [hz, hx.x_one] using hinit
  have hjs : j ≤ s := by omega
  have ht : 1 ≤ j := by omega
  have pre := prefix_le hx hjs
  obtain ⟨b,hb,_⟩ := (MonoIncExtrap.lemma_3 h pre ht).1
  have he : 0 < 1-I.η := by linarith [eta_bound h]
  have hθ : 1 ≤ theta I γ j := by
    apply Finset.one_le_prod
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have := (step_bounds h hx i (by omega)).1
    have := h.μ_pos
    exact le_add_of_nonneg_right (by positivity)
  have hd := MonoIncExtrap.lemma_5 h pre ht
  rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hq (by linarith : 0 < theta I γ j)), hx.x_zero] at hd
  refine ⟨⟨b,hb⟩, (le_div_iff₀ hr).2 ?_⟩
  change ‖x (j+1)-z‖ * Real.sqrt q ≤ ‖I.x0-z‖
  have h2 : (‖x (j+1)-z‖ * Real.sqrt q)^2 ≤ ‖I.x0-z‖^2 := by
    rw [mul_pow, hsqrt]
    change ‖x (j+1)-z‖^2 * (q*theta I γ j) ≤ _ at hd
    nlinarith only [hd,mul_nonneg (mul_nonneg (sq_nonneg ‖x (j+1)-z‖) hq.le) (sub_nonneg.mpr hθ)]
  nlinarith [norm_nonneg (I.x0-z), mul_nonneg (norm_nonneg (x (j+1)-z)) hr.le]

private theorem accepts_small {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N j} (hx : IsPrefix I x γ N j)
    {LS L : ℝ} (hv : ValidS B I z LS L)
    (hxp : x j ∈ setS B z (I.r0 z) I.ν) (hxc : x (j+1) ∈ setS B z (I.r0 z) I.ν)
    (m : ℕ) (hsmall : I.step (γ j) m * L ≤ xi I.ν I.η) :
    I.Accepts (x j) (x (j+1)) (γ j) m := by
  let g := I.step (γ j) m
  let y := I.trial (x j) (x (j+1)) (γ j) g
  have hp := (step_bounds h hx j le_rfl).1
  have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
  have hg : 0 < g := mul_pos hm (pow_pos h.δ_pos _)
  have hmax : g ≤ I.γ0 := (mul_le_of_le_one_right hm.le
    (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)
  have hy := MonoIncExtrap.lemma_6 h hx hv.1 hv.2.2.1 hxp hxc hg hmax
  have hc : x (j+1) ∈ setShat B z (I.r0 z) I.ν I.γ0 LS := by
    refine ⟨hxc.1,hxc.2.trans ?_⟩
    unfold setS setShat ballIn at *
    change I.r0 z / Real.sqrt (1-2*I.ν^2) ≤ (5+9*I.γ0*LS)*I.r0 z / (3*Real.sqrt (1-2*I.ν^2))
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hr : 0 ≤ I.r0 z := norm_nonneg _
    nlinarith [mul_nonneg hr (mul_nonneg h.γ0_pos.le hv.1.le)]
  have hf := hv.2.2.2 y hy _ hc
  change ‖I.F y-I.F (x (j+1)) - (I.η*g⁻¹) • (y-x (j+1))‖ ≤ _
  have hcoeff : L + I.η*g⁻¹ ≤ I.ν*(1-I.η)*g⁻¹ := by
    apply le_of_mul_le_mul_right (a := g) _ hg
    change g*L ≤ I.ν*(1-I.η)-I.η at hsmall
    field_simp
    linarith
  calc
    _ ≤ ‖I.F y-I.F (x (j+1))‖ + ‖(I.η*g⁻¹) • (y-x (j+1))‖ := norm_sub_le .. 
    _ ≤ L * ‖y-x (j+1)‖ + (I.η*g⁻¹) * ‖y-x (j+1)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.η_nonneg (inv_pos.mpr hg).le)]
      linarith
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg1.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg1.Standing B I xstar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {γ : ℕ → ℝ} {n' : ℕ → ℕ} {s : ℕ}
    (hx : Alg1.IsPrefix I x γ n' s)
    (hstop : 1 ≤ s → ¬ Alg1.StoppedAt I x γ s)
    (hs : x s ∈ Alg1.setS B xstar (I.r0 xstar) I.ν)
    (hs' : x (s + 1) ∈ Alg1.setS B xstar (I.r0 xstar) I.ν)
    {LS LShat : ℝ} (hv : Alg1.ValidS B I xstar LS LShat) :
    ∃ m : ℕ, IsLeast {m | I.Accepts (x s) (x (s + 1)) (γ s) m} m ∧
      m + ∑ i ∈ Finset.Icc 1 s, n' i ≤ I.Mconst LShat + (s + 1) := by
  let M := I.Mconst LShat
  let count (j : ℕ) := ∑ i ∈ Finset.Icc 1 j, n' i
  have count_next (j : ℕ) : count (j+1) = count j + n' (j+1) :=
    Finset.sum_Icc_succ_top (by omega) _
  have hxi : 0 < xi I.ν I.η := by
    have hp : 0 < 1 + I.ν := by linarith [hI.ν_pos]
    have := (lt_div_iff₀ hp).mp hI.η_lt
    unfold xi
    linarith
  have hceil : I.γ0 * I.δ^M * LShat ≤ xi I.ν I.η := by
    let q := xi I.ν I.η / (I.γ0*LShat)
    have hden := mul_pos hI.γ0_pos hv.2.1
    have hq : 0 < q := div_pos hxi hden
    have hlog := Real.log_neg hI.δ_pos hI.δ_lt_one
    have upper : Real.log q / Real.log I.δ ≤ (M : ℝ) := Nat.le_ceil _
    have hpow : I.δ^M ≤ q := (Real.log_le_log_iff (pow_pos hI.δ_pos _) hq).mp (by
      rw [Real.log_pow]; exact (div_le_iff_of_neg hlog).mp upper)
    have := (le_div_iff₀ hden).mp hpow
    linarith
  have drop (j m : ℕ) (hj : j ≤ s) :
      I.step (γ j) m * I.δ^(j+1) ≤ γ j * I.δ^j * I.δ^m := by
    unfold Input.step
    calc
      _ ≤ (I.δ⁻¹ * γ j * I.δ^m) * I.δ^(j+1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_pos hI.δ_pos m).le) (pow_pos hI.δ_pos _).le 
      _ = _ := by rw [pow_succ]; field_simp [hI.δ_pos.ne']
  have prefix_bound (j : ℕ) (hj : j ≤ s) : γ j * I.δ^j ≤ I.γ0 * I.δ^(count j) := by
    induction j with
    | zero => simp [count, hx.γ_zero]
    | succ j ih =>
      rw [hx.γ_succ j (by omega), count_next, pow_add I.δ (count j), ← mul_assoc I.γ0]
      exact (drop j _ (by omega)).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (pow_pos hI.δ_pos _).le)
  have trial (j : ℕ) (hj : j ≤ s) (budget : count j ≤ M+j+1)
      (hp : x j ∈ setS B xstar (I.r0 xstar) I.ν)
      (hc : x (j+1) ∈ setS B xstar (I.r0 xstar) I.ν) :
      I.Accepts (x j) (x (j+1)) (γ j) (M+j+1-count j) := by
    let m := M+j+1-count j
    have add : count j + m = M+(j+1) := by dsimp [m]; omega
    have aux := (drop j m hj).trans (mul_le_mul_of_nonneg_right (prefix_bound j hj) (pow_pos hI.δ_pos m).le)
    rw [mul_assoc I.γ0, ← pow_add, add, pow_add I.δ M, ← mul_assoc I.γ0] at aux
    have hh := le_of_mul_le_mul_right aux (pow_pos hI.δ_pos (j+1))
    exact accepts_small hI (prefix_le hx hj) hv hp hc m ((mul_le_mul_of_nonneg_right hh hv.2.1.le).trans hceil)
  have budget (j : ℕ) (hj : j ≤ s) : count j ≤ M+j := by
    induction j with
    | zero => simp [count]
    | succ j ih =>
      have hav := trial j (by omega) (by have := ih (by omega); omega)
        (all_mem hI hx j (by omega)) (all_mem hI hx (j+1) (by omega))
      have hleast := (hx.least j (by omega)).2 hav
      rw [count_next]
      have := ih (by omega)
      omega
  have hsBudget := budget s le_rfl
  have passes := trial s le_rfl (by omega) hs hs'
  classical
  let P (m : ℕ) := I.Accepts (x s) (x (s+1)) (γ s) m
  have hex : ∃ m, P m := ⟨_,passes⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩, ?_⟩
  have hfind := Nat.find_min' hex passes
  change Nat.find hex + count s ≤ M+(s+1)
  omega
