-- Prove2me | solution 1 for MonoIncExtrap.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T06:19:04.108158+00:00
-- url     : https://prove2.me/submissions/0cc2298a-f097-4ca4-aade-182049f30e22

import Theorems.hex_5a.hex_30.Thm_MonoIncExtrap_theorem_1
import Theorems.hex_1a.hex_a2.Thm_MonoIncExtrap_lemma_1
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


private theorem xi_pos {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) : 0 < xi I.ν I.η := by
  have hp : 0 < 1 + I.ν := by linarith [h.ν_pos]
  have hh := (lt_div_iff₀ hp).mp h.η_lt
  unfold xi
  linarith

private theorem minStep_pos {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {L : ℝ} (hL : 0 < L) :
    0 < minStep L I.δ (xi I.ν I.η) I.γ0 :=
  lt_min (mul_pos (mul_pos (inv_pos.mpr hL) h.δ_pos) (xi_pos h)) h.γ0_pos

private theorem gamma_lower {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N t} (hx : IsPrefix I x γ N t)
    {L Lhat : ℝ} (hv : ValidS B I z L Lhat) :
    ∀ i ≤ t, minStep Lhat I.δ (xi I.ν I.η) I.γ0 ≤ γ i := by
  intro i
  induction i with
  | zero => intro _; rw [hx.γ_zero]; exact min_le_right _ _
  | succ i ih =>
    intro hi
    have hit : i < t := by omega
    have hprev := ih (by omega)
    let lb := minStep Lhat I.δ (xi I.ν I.η) I.γ0
    change lb ≤ γ (i+1)
    by_cases hzero : N (i+1) = 0
    · rw [hx.γ_succ i hit, hzero, Input.step, pow_zero, mul_one]
      refine le_min (min_le_right ..) (hprev.trans ?_)
      have hδ : (1 : ℝ) ≤ I.δ⁻¹ := (one_le_inv₀ h.δ_pos).2 h.δ_lt_one.le
      have hγ := (step_bounds h hx i (by omega)).1
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ hγ.le
    · let m := N (i+1) - 1
      have hm : m + 1 = N (i+1) := by dsimp [m]; omega
      have hxy := (theorem_1 h).2 x γ N t hx
      have hbad : ¬ I.Accepts (x i) (x (i+1)) (γ i) m := by
        intro hp
        have := (hx.least i hit).2 hp
        omega
      have hbig : xi I.ν I.η < I.step (γ i) m * Lhat := by
        by_contra! hs
        exact hbad (accepts_small h (prefix_le hx (by omega : i ≤ t)) hv
          (hxy.1 i (by omega)) (hxy.1 (i+1) (by omega)) m hs)
      have hdiv := (div_lt_iff₀ hv.2.1).2 hbig
      have hmul := mul_le_mul_of_nonneg_right hdiv.le h.δ_pos.le
      have hstep : I.step (γ i) m * I.δ = γ (i+1) := by
        rw [hx.γ_succ i hit, ← hm, Input.step, Input.step, pow_succ, mul_assoc]
      rw [hstep] at hmul
      exact (min_le_left _ _).trans (by
        simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul)

private theorem prefix_extend {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N t} (hx : IsPrefix I x γ N t)
    (hns : 1 ≤ t → ¬ StoppedAt I x γ t) :
    ∃ (x' : ℕ → E n) (γ' : ℕ → ℝ) (N' : ℕ → ℕ), IsPrefix I x' γ' N' (t+1) := by
  classical
  obtain ⟨m, hm⟩ := (theorem_1 h).1 x γ N t hx hns
  let g := I.step (γ t) m
  let y := I.trial (x t) (x (t+1)) (γ t) g
  let x' := Function.update x (t+2) y
  let γ' := Function.update γ (t+1) g
  let N' := Function.update N (t+1) m
  have hxold (j : ℕ) (hj : j ≤ t+1) : x' j = x j := Function.update_of_ne (by omega) _ _
  have hγold (j : ℕ) (hj : j ≤ t) : γ' j = γ j := Function.update_of_ne (by omega) _ _
  have hNold (j : ℕ) (hj : j ≤ t) : N' j = N j := Function.update_of_ne (by omega) _ _
  have hxnew : x' (t+2) = y := Function.update_self _ _ _
  have hγnew : γ' (t+1) = g := Function.update_self _ _ _
  have hNnew : N' (t+1) = m := Function.update_self _ _ _
  refine ⟨x', γ', N', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hxold 0 (by omega), hx.x_zero]
  · rw [hxold 1 (by omega), hx.x_one]
  · rw [hγold 0 (by omega), hx.γ_zero]
  · intro i hi
    by_cases he : i = t
    · subst i
      rw [hxold _ (by omega), hxold _ le_rfl, hγold _ le_rfl, hNnew]
      exact hm
    · have hit : i < t := by omega
      rw [hxold _ (by omega), hxold _ (by omega), hγold _ (by omega), hNold _ (by omega)]
      exact hx.least i hit
  · intro i hi
    by_cases he : i = t
    · subst i
      rw [hγnew, hγold _ le_rfl, hNnew]
    · have hit : i < t := by omega
      rw [hγold _ (by omega), hγold _ (by omega), hNold _ (by omega)]
      exact hx.γ_succ i hit
  · intro i hi
    by_cases he : i = t
    · subst i
      rw [hxnew, hxold _ (by omega), hxold _ le_rfl, hγold _ le_rfl, hγnew]
    · have hit : i < t := by omega
      rw [hxold _ (by omega), hxold _ (by omega), hxold _ (by omega),
        hγold _ (by omega), hγold _ (by omega)]
      exact hx.x_succ i hit
  · intro i hi
    rw [hxold _ (by omega), hxold _ (by omega), hxold _ (by omega),
      hγold _ (by omega), hγold _ (by omega)]
    by_cases he : i + 1 = t
    · have hh := hns (by omega)
      unfold StoppedAt at hh
      simpa only [← he, Nat.add_sub_cancel, Nat.add_assoc] using hh
    · exact hx.no_stop i (by omega)

private theorem stoppable_or_prefix {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) (k : ℕ) :
    (∃ x γ N t, Stops I x γ N t ∧ t ≤ k) ∨
      (∃ x γ N, IsPrefix I x γ N k) := by
  classical
  induction k with
  | zero =>
    right
    refine ⟨fun _ => I.x0, fun _ => I.γ0, fun _ => 0, ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
    all_goals omega
  | succ k ih =>
    rcases ih with ⟨x, γ, N, t, ht, hk⟩ | ⟨x, γ, N, hx⟩
    · exact Or.inl ⟨x, γ, N, t, ht, by omega⟩
    · by_cases hstop : 1 ≤ k ∧ StoppedAt I x γ k
      · exact Or.inl ⟨x, γ, N, k, ⟨hstop.1, hx, hstop.2⟩, by omega⟩
      · exact Or.inr (prefix_extend h hx (fun h1 h2 => hstop ⟨h1,h2⟩))

private theorem vSeq_eq_stopVec {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N t} (hx : IsPrefix I x γ N t) :
    vSeq I x γ t = I.stopVec (x (t-1)) (x t) (x (t+1)) (γ (t-1)) (γ t) := by
  have hg := (step_bounds h hx t le_rfl).1.ne'
  unfold vSeq Delta betaSeq alphaSeq Input.stopVec
  rw [smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hg, one_smul,
    ← mul_assoc, inv_mul_cancel₀ hg, one_mul, Nat.add_sub_cancel]
  abel

private theorem stopped_has_witness {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N t} (hx : Stops I x γ N t) :
    ∃ v ∈ sumOp I.F B (x (t+1)), ‖v‖ ≤ I.ε := by
  refine ⟨vSeq I x γ t, (MonoIncExtrap.lemma_3 h hx.2.1 hx.1).1, ?_⟩
  rw [vSeq_eq_stopVec h hx.2.1]
  exact hx.2.2


private theorem stop_at_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N} {L Lhat : ℝ} (hv : ValidS B I z L Lhat)
    (hx : IsPrefix I x γ N (I.Tconst (I.r0 z) L Lhat)) :
    StoppedAt I x γ (I.Tconst (I.r0 z) L Lhat) := by
  let t := I.Tconst (I.r0 z) L Lhat
  change IsPrefix I x γ N t at hx
  change StoppedAt I x γ t
  let q := 1 - 2 * I.ν ^ 2
  let m := minStep Lhat I.δ (xi I.ν I.η) I.γ0
  let a := 1 + 2 * I.μ / (1 - I.η) * m
  let r := I.r0 z
  let u : ℝ := ((t-3 : ℕ) : ℝ) / 2
  let S := Real.sqrt q * a ^ u
  let D := 2 * r / S
  have ht : 3 ≤ t := by dsimp [t, Input.Tconst]; omega
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [h.ν_le, mul_nonneg (sub_nonneg.mpr h.ν_le)
      (show 0 ≤ 1/2 + I.ν by linarith [h.ν_pos])]
  have hqr := Real.sqrt_pos.mpr hq
  have hm : 0 < m := minStep_pos h hv.2.1
  have heta : 0 < 1 - I.η := by linarith [eta_bound h]
  have ha : 1 < a := by
    have := mul_pos (div_pos (mul_pos (by norm_num : (0:ℝ)<2) h.μ_pos) heta) hm
    dsimp [a]
    linarith
  have ha0 : 0 < a := by linarith
  have hS : 0 < S := mul_pos hqr (Real.rpow_pos_of_pos ha0 _)
  have hr : 0 ≤ r := norm_nonneg _
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num) hr) hS.le
  have hSsq : S ^ 2 = q * a ^ (t-3) := by
    dsimp only [S]
    rw [mul_pow, Real.sq_sqrt hq.le, ← Real.rpow_natCast (a ^ u) 2,
      ← Real.rpow_mul ha0.le]
    have hu : u * (2 : ℝ) = ((t-3 : ℕ) : ℝ) := by dsimp [u]; ring
    simp only [Nat.cast_ofNat]
    rw [hu, Real.rpow_natCast]
  have hθ (k : ℕ) (hk : 1 ≤ k) (hkt : k ≤ t) :
      a ^ (k-1) ≤ theta I γ k := by
    have hp : (∏ _ ∈ Finset.Icc 1 (k-1), a) = a ^ (k-1) := by
      simp
    rw [← hp]
    apply Finset.prod_le_prod (fun _ _ => ha0.le)
    intro i hi
    have hs := gamma_lower h hx hv i (by have := (Finset.mem_Icc.mp hi).2; omega)
    change m ≤ γ i at hs
    have hvnon : 0 ≤ 2 * I.μ / (1 - I.η) :=
      div_nonneg (mul_nonneg (by norm_num) h.μ_pos.le) heta.le
    have hh := mul_le_mul_of_nonneg_left hs hvnon
    dsimp only [a]
    calc
      _ ≤ 1 + (2 * I.μ / (1 - I.η)) * γ i := by linarith only [hh]
      _ = _ := by ring
  have point_bound (k : ℕ) (hk : t-2 ≤ k) (hkt : k ≤ t) :
      ‖x (k+1) - z‖ ≤ r / S := by
    have hk1 : 1 ≤ k := by omega
    have hp := (pow_le_pow_right₀ ha.le (show t-3 ≤ k-1 by omega)).trans (hθ k hk1 hkt)
    have hθpos : 0 < theta I γ k := (pow_pos ha0 _).trans_le hp
    have hb := MonoIncExtrap.lemma_5 h (prefix_le hx hkt) hk1
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hq hθpos), hx.x_zero] at hb
    apply (le_div_iff₀ hS).2
    have hsq : (‖x (k+1) - z‖ * S) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow, hSsq]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hq.le) (sq_nonneg _)).trans hb
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hr hsq
  have h₀ : ‖x (t-1) - z‖ ≤ r/S := by
    simpa only [show t-2+1 = t-1 by omega] using point_bound (t-2) le_rfl (by omega)
  have h₁ : ‖x t - z‖ ≤ r/S := by
    simpa only [show t-1+1 = t by omega] using point_bound (t-1) (by omega) (by omega)
  have h₂ := point_bound t (by omega) le_rfl
  have hd₀ : ‖x t - x (t-1)‖ ≤ D := by
    calc ‖x t - x (t-1)‖ = ‖(x t - z) - (x (t-1) - z)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x t - z‖ + ‖x (t-1) - z‖ := norm_sub_le _ _
      _ ≤ r/S + r/S := add_le_add h₁ h₀
      _ = D := by dsimp [D]; ring
  have hd₁ : ‖x (t+1) - x t‖ ≤ D := by
    calc ‖x (t+1) - x t‖ = ‖(x (t+1) - z) - (x t - z)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x (t+1) - z‖ + ‖x t - z‖ := norm_sub_le _ _
      _ ≤ r/S + r/S := add_le_add h₂ h₁
      _ = D := by dsimp [D]; ring
  have hxmem := ((theorem_1 h).2 x γ N t hx).1
  have hF₀ : ‖I.F (x t) - I.F (x (t-1))‖ ≤ L * D :=
    (hv.2.2.1 _ (hxmem t (by omega)) _ (hxmem (t-1) (by omega))).trans
      (mul_le_mul_of_nonneg_left hd₀ hv.1.le)
  have hF₁ : ‖I.F (x (t+1)) - I.F (x t)‖ ≤ L * D :=
    (hv.2.2.1 _ (hxmem (t+1) le_rfl) _ (hxmem t (by omega))).trans
      (mul_le_mul_of_nonneg_left hd₁ hv.1.le)
  let g := γ t
  let gp := γ (t-1)
  let b := I.beta gp g
  let α := I.alpha gp g
  let k := 1 + 2 * I.μ * gp / (1 - I.η)
  have hg : 0 < g := (step_bounds h hx t le_rfl).1
  have hg0 : g ≤ I.γ0 := (step_bounds h hx t le_rfl).2
  have hgm : m ≤ g := gamma_lower h hx hv t le_rfl
  have hp : 0 < gp := (step_bounds h hx (t-1) (by omega)).1
  have hp0 : gp ≤ I.γ0 := (step_bounds h hx (t-1) (by omega)).2
  have hk : 1 ≤ k := by
    dsimp [k]
    have hqp : 0 ≤ 2 * I.μ * gp / (1 - I.η) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.μ_pos.le) hp.le) heta.le
    linarith
  have hk0 : 0 < k := by linarith
  have hkinv : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have hgb : g * b = gp * k⁻¹ := by
    dsimp [b, Input.beta, k]
    field_simp [hg.ne']
  have hgb0 : g * b ≤ I.γ0 := by
    rw [hgb]
    exact (mul_le_of_le_one_right hp.le hkinv).trans hp0
  have hb : 0 ≤ b := by
    apply nonneg_of_mul_nonneg_left _ hg
    rw [mul_comm b g, hgb]
    positivity
  have hα : α = I.η * k⁻¹ := by
    change I.η * g * b / gp = _
    rw [mul_assoc, hgb]
    field_simp [hp.ne'] <;> ring
  have hα0 : 0 ≤ α := by rw [hα]; exact mul_nonneg h.η_nonneg (inv_pos.mpr hk0).le
  have hα1 : α ≤ 1 / 3 := by
    rw [hα]
    exact (mul_le_of_le_one_right h.η_nonneg hkinv).trans (eta_bound h).le
  let W := (4/3 + 2 * I.γ0 * L) * D
  have hW : 0 ≤ W := by
    exact mul_nonneg (add_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) h.γ0_pos.le) hv.1.le)) hD
  have hvect :
      ‖(x t - x (t+1)) + α • (x t - x (t-1))‖ ≤ D + (1/3)*D := by
    calc
      _ ≤ ‖x t - x (t+1)‖ + ‖α • (x t - x (t-1))‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0, norm_sub_rev (x t) (x (t+1))]
        exact add_le_add hd₁
          ((mul_le_mul_of_nonneg_left hd₀ hα0).trans (mul_le_mul_of_nonneg_right hα1 hD))
  have hnorm : ‖I.stopVec (x (t-1)) (x t) (x (t+1)) gp g‖ ≤ W / m := by
    rw [show I.stopVec (x (t-1)) (x t) (x (t+1)) gp g =
      g⁻¹ • ((x t - x (t+1)) + α • (x t - x (t-1))) +
        (I.F (x (t+1)) - I.F (x t)) - b • (I.F (x t) - I.F (x (t-1))) by
        dsimp [Input.stopVec, α, b]
        abel]
    calc
      _ ≤ (‖g⁻¹ • ((x t - x (t+1)) + α • (x t - x (t-1)))‖ +
          ‖I.F (x (t+1)) - I.F (x t)‖) + ‖b • (I.F (x t) - I.F (x (t-1)))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ g⁻¹ * (D + (1/3)*D) + L * D + b * (L * D) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (inv_pos.mpr hg).le, abs_of_nonneg hb]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hvect (inv_pos.mpr hg).le) hF₁)
          (mul_le_mul_of_nonneg_left hF₀ hb)
      _ = ((4/3 + g * L + (g * b) * L) * D) / g := by field_simp [hg.ne']; ring
      _ ≤ W / m := by
        apply le_trans (div_le_div_of_nonneg_right _ hg.le) (div_le_div_of_nonneg_left hW hm hgm)
        apply mul_le_mul_of_nonneg_right _ hD
        have h1 := mul_le_mul_of_nonneg_right hg0 hv.1.le
        have h2 := mul_le_mul_of_nonneg_right hgb0 hv.1.le
        linarith only [h1, h2]
  have hfinal : W / m ≤ I.ε := by
    by_cases hr0 : r = 0
    · simp [W, D, hr0, h.ε_pos.le]
    have hp_r : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    let ratio := r * (8 + 12 * I.γ0 * L) / (3 * I.ε * Real.sqrt q * m)
    have hden : 0 < 3 * I.ε * Real.sqrt q * m :=
      mul_pos (mul_pos (mul_pos (by norm_num) h.ε_pos) hqr) hm
    have hratio : 0 < ratio := by
      exact div_pos (mul_pos hp_r (add_pos_of_pos_of_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (by norm_num) h.γ0_pos.le) hv.1.le))) hden
    have hlog : 0 < Real.log a := Real.log_pos ha
    have hc : 2 * Real.log ratio / Real.log a ≤ ((t-3 : ℕ) : ℝ) := by
      have ht' : t-3 = ⌈2 * Real.log ratio / Real.log a⌉₊ := by
        change 3 + ⌈2 * Real.log ratio / Real.log a⌉₊ - 3 = _
        omega
      rw [ht']
      exact Nat.le_ceil _
    have hpow : ratio ≤ a ^ u := (Real.log_le_log_iff hratio (Real.rpow_pos_of_pos ha0 _)).mp (by
      rw [Real.log_rpow ha0]
      have hh := (div_le_iff₀ hlog).mp hc
      dsimp [u]
      linarith only [hh])
    have hh := (div_le_iff₀ hden).mp hpow
    apply (div_le_iff₀ hm).2
    dsimp [W,D]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hS).2
    dsimp [S]
    nlinarith only [hh]
  exact hnorm.trans hfinal

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg1.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg1.Standing B I xstar) :
    (∃ LS LShat : ℝ, Alg1.ValidS B I xstar LS LShat) ∧
    ∀ LS LShat : ℝ, Alg1.ValidS B I xstar LS LShat →
      (∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℕ → ℝ) (n' : ℕ → ℕ) (last : ℕ),
        Alg1.Stops I x γ n' last) ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℕ → ℝ) (n' : ℕ → ℕ) (last : ℕ),
        Alg1.Stops I x γ n' last →
          last ≤ I.Tconst (I.r0 xstar) LS LShat ∧
          IsResidualSolution I.F B I.ε (x (last + 1)) ∧
          Alg1.opCount n' last ≤ I.Nconst (I.r0 xstar) LS LShat := by
  refine ⟨MonoIncExtrap.lemma_1 hI, fun LS LShat hv => ?_⟩
  let t := I.Tconst (I.r0 xstar) LS LShat
  have ht : 3 ≤ t := by dsimp [t, Input.Tconst]; omega
  constructor
  · rcases stoppable_or_prefix hI t with ⟨x, γ, N, k, hk, _⟩ | ⟨x, γ, N, hx⟩
    · exact ⟨x, γ, N, k, hk⟩
    · exact ⟨x, γ, N, t, ⟨by omega, hx, stop_at_bound hI hv hx⟩⟩
  · intro x γ N last hx
    have hlt : last ≤ t := by
      by_contra! h
      have hs := stop_at_bound hI hv (prefix_le hx.2.1 h.le)
      have hn := hx.2.1.no_stop (t-1) (by omega)
      unfold StoppedAt at hs
      exact hn (by simpa only [show t-1+1 = t by omega, show t-1+2 = t+1 by omega] using hs)
    refine ⟨hlt, ?_, ?_⟩
    · obtain ⟨v, hv, hn⟩ := stopped_has_witness hI hx
      refine ⟨?_, ?_⟩
      · obtain ⟨b, hb, _⟩ := hv
        exact ⟨b, hb⟩
      · have hb : BddBelow ((fun y : E n => ‖y‖) '' sumOp I.F B (x (last+1))) :=
          ⟨0, by rintro _ ⟨w, _, rfl⟩; positivity⟩
        exact (csInf_le hb ⟨v, hv, rfl⟩).trans hn
    · have hc := ((theorem_1 hI).2 x γ N last hx.2.1).2 LS LShat hv
      unfold opCount Input.Nconst
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      change (∑ i ∈ Finset.Icc 1 last, N i) ≤ ceilLog LShat I.δ (xi I.ν I.η) I.γ0 + last at hc
      omega

