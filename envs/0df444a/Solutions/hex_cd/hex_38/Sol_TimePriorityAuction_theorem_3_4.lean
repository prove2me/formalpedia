-- Prove2me | solution 1 for TimePriorityAuction.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:43.146702+00:00
-- url     : https://prove2.me/submissions/2bf630f0-3268-4a41-bd2a-a7fa25e54747

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
import Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff
import Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff

set_option autoImplicit false

namespace TimePriorityAuction.Aux34

open Real Set Finset TimePriorityAuction

/-! ## Sums of deviation profiles -/

lemma sum_update_const {N : ℕ} (i : Fin N) (k y : ℝ) :
    ∑ j, Function.update (fun _ : Fin N => k) i y j = y + ((N : ℝ) - 1) * k := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
  rw [Nat.cast_sub this]; simp

lemma baseline_dev {N : ℕ} (V : ℝ) (C : ℝ → ℝ) (i : Fin N) (k y : ℝ) :
    baselinePayoff N V C i (Function.update (fun _ => k) i y) =
      V * (y / (y + ((N : ℝ) - 1) * k)) - C y := by
  unfold baselinePayoff
  rw [sum_update_const]; simp

lemma baseline_at {N : ℕ} (V : ℝ) (C : ℝ → ℝ) (i : Fin N) (k : ℝ) :
    baselinePayoff N V C i (fun _ => k) = V * (k / (k + ((N : ℝ) - 1) * k)) - C k := by
  have := baseline_dev (N := N) V C i k k
  simpa using this

lemma race_winner_dev {N : ℕ} (V lam T : ℝ) (C : ℝ → ℝ) (w : Fin N) (kl kw y : ℝ) :
    racePayoff N V lam T C w w (Function.update (raceProfile N w kl kw) w y) =
      V * (1 - (((N : ℝ) - 1) * kl) / (y + ((N : ℝ) - 1) * kl) * Real.exp (-(y * lam * T)))
        - C y := by
  unfold racePayoff
  simp only [if_true, Function.update_self]
  have hs : ∑ j ∈ Finset.univ.erase w, Function.update (raceProfile N w kl kw) w y j
      = ((N : ℝ) - 1) * kl := by
    rw [Finset.sum_congr rfl (g := fun _ => kl)]
    · simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact w.elim0)
      rw [Nat.cast_sub this]; simp
    · intro j hj
      have hj' : j ≠ w := Finset.ne_of_mem_erase hj
      simp [raceProfile, hj']
  rw [hs]

lemma race_loser_dev {N : ℕ} (V lam T : ℝ) (C : ℝ → ℝ) (w i : Fin N) (hi : i ≠ w)
    (kl kw y : ℝ) :
    racePayoff N V lam T C w i (Function.update (raceProfile N w kl kw) i y) =
      V * (y / (kw + (y + ((N : ℝ) - 2) * kl)) * Real.exp (-(kw * lam * T))) - C y := by
  unfold racePayoff
  simp only [hi, if_false, Function.update_self, Function.update_of_ne hi.symm]
  have hw : raceProfile N w kl kw w = kw := by simp [raceProfile]
  have hs : ∑ j ∈ Finset.univ.erase w, Function.update (raceProfile N w kl kw) i y j
      = y + ((N : ℝ) - 2) * kl := by
    have him : i ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rw [Finset.sum_update_of_mem him]
    rw [Finset.sum_congr rfl (g := fun _ => kl)]
    · simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem him,
        Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      have h2 : 2 ≤ N := by
        by_contra h
        push Not at h
        interval_cases N
        · exact i.elim0
        · exact hi (Subsingleton.elim _ _)
      have : N - 1 - 1 = N - 2 := by omega
      rw [this, Nat.cast_sub h2]; simp
    · intro j hj
      have hj' : j ≠ w := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hj).1
      simp [raceProfile, hj']
  rw [hs, hw]

lemma race_loser_at {N : ℕ} (V lam T : ℝ) (C : ℝ → ℝ) (w i : Fin N) (hi : i ≠ w)
    (kl kw : ℝ) :
    racePayoff N V lam T C w i (raceProfile N w kl kw) =
      V * (kl / (kw + (kl + ((N : ℝ) - 2) * kl)) * Real.exp (-(kw * lam * T))) - C kl := by
  have := race_loser_dev V lam T C w i hi kl kw kl
  have hupd : Function.update (raceProfile N w kl kw) i kl = raceProfile N w kl kw := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [raceProfile, hi]
    · simp [Function.update_of_ne hj]
  rwa [hupd] at this

lemma race_winner_at {N : ℕ} (V lam T : ℝ) (C : ℝ → ℝ) (w : Fin N) (kl kw : ℝ) :
    racePayoff N V lam T C w w (raceProfile N w kl kw) =
      V * (1 - (((N : ℝ) - 1) * kl) / (kw + ((N : ℝ) - 1) * kl) * Real.exp (-(kw * lam * T)))
        - C kw := by
  have := race_winner_dev V lam T C w kl kw kw
  have hupd : Function.update (raceProfile N w kl kw) w kw = raceProfile N w kl kw := by
    funext j
    by_cases hj : j = w
    · subst hj; simp [raceProfile]
    · simp [Function.update_of_ne hj]
  rwa [hupd] at this

/-! ## Facts about the cost class -/

section cost
variable {C : ℝ → ℝ} (hC : IsLatencyCost C)
include hC

lemma cost_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt C (derivWithin C (Ici 0) x) x := by
  have hmem : Ici (0 : ℝ) ∈ nhds x := Ici_mem_nhds hx
  have hd : DifferentiableAt ℝ C x := (hC.2.1 x (le_of_lt hx)).differentiableAt hmem
  rw [derivWithin_of_mem_nhds hmem]
  exact hd.hasDerivAt

lemma cost_deriv_mono : MonotoneOn (derivWithin C (Ici 0)) (Ici 0) :=
  hC.2.2.2.2.1.monotoneOn_derivWithin hC.2.1

lemma cost_slope_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    C y - C x ≤ derivWithin C (Ici 0) y * (y - x) := by
  have h := hC.2.2.2.2.1.slope_le_derivWithin (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy.le))
    hxy (hC.2.1 y (mem_Ici.mpr (hx.trans hxy.le)))
  rw [slope_def_field] at h
  have hpos : 0 < y - x := sub_pos.mpr hxy
  rwa [div_le_iff₀ hpos] at h

lemma cost_continuousWithinAt_zero : ContinuousWithinAt C (Ici 0) 0 :=
  (hC.2.1.continuousOn) 0 (mem_Ici.mpr le_rfl)

/-- For any `ε > 0` there is a small `y > 0` with `C y - C 0 < ε`. -/
lemma cost_small {ε : ℝ} (hε : 0 < ε) : ∃ y : ℝ, 0 < y ∧ C y - C 0 < ε := by
  have h := cost_continuousWithinAt_zero hC
  rw [Metric.continuousWithinAt_iff] at h
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  refine ⟨δ / 2, by positivity, ?_⟩
  have := hδ' (x := δ / 2) (mem_Ici.mpr (by positivity))
    (by rw [Real.dist_eq]; rw [abs_of_nonneg (by linarith)]; linarith)
  rw [Real.dist_eq] at this
  linarith [le_abs_self (C (δ / 2) - C 0)]

end cost

/-- First-order condition at an interior global maximum on `[0, ∞)`. -/
lemma foc_of_max {f : ℝ → ℝ} {x f' : ℝ} (hx : 0 < x) (hmax : ∀ y, 0 ≤ y → f y ≤ f x)
    (hf : HasDerivAt f f' x) : f' = 0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ hf
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hmax y (le_of_lt hy)


section
variable {C : ℝ → ℝ} (hC : IsLatencyCost C)
include hC

lemma baseline_pos {N : ℕ} (hN : 3 ≤ N) {V : ℝ} (hV : 0 < V) {k : ℝ}
    (hk : IsSymBaselineNE N V C k) : 0 < k := by
  let i0 : Fin N := ⟨0, by omega⟩
  have hk0 : 0 ≤ k := hk.1 i0
  rcases hk0.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  obtain ⟨y, hy, hCy⟩ := cost_small hC hV
  have := hk.2 i0 y (mem_Ici.mpr hy.le)
  rw [baseline_dev, baseline_at] at this
  simp only [mul_zero, add_zero, div_zero, zero_div] at this
  rw [div_self hy.ne'] at this
  linarith

lemma baseline_foc {N : ℕ} (hN : 3 ≤ N) {V : ℝ} (hV : 0 < V) {k : ℝ}
    (hk : IsSymBaselineNE N V C k) :
    derivWithin C (Ici 0) k = V * (((N : ℝ) - 1) * k / (k + ((N : ℝ) - 1) * k) ^ 2) := by
  have hkp := baseline_pos hC hN hV hk
  let i0 : Fin N := ⟨0, by omega⟩
  set B := ((N : ℝ) - 1) * k with hB
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hBp : 0 < B := by rw [hB]; nlinarith
  have hmax : ∀ y, 0 ≤ y → (fun y => V * (y / (y + B)) - C y) y ≤
      (fun y => V * (y / (y + B)) - C y) k := by
    intro y hy
    have := hk.2 i0 y (mem_Ici.mpr hy)
    rw [baseline_dev, baseline_at] at this
    simpa [hB] using this
  have hne : k + B ≠ 0 := by linarith
  have hd : HasDerivAt (fun y => V * (y / (y + B)) - C y)
      (V * ((1 * (k + B) - k * 1) / (k + B) ^ 2) - derivWithin C (Ici 0) k) k := by
    apply HasDerivAt.sub _ (cost_hasDerivAt hC hkp)
    apply HasDerivAt.const_mul
    exact (hasDerivAt_id k).div ((hasDerivAt_id k).add_const B) hne
  have := foc_of_max hkp hmax hd
  have e : (1 * (k + B) - k * 1) = B := by ring
  rw [e] at this
  linarith

/-- Membership facts and the two one-player best-response inequalities for the race. -/
lemma race_facts {N : ℕ} (hN : 3 ≤ N) {V lam T : ℝ} {kl kw : ℝ}
    (h : IsSymRaceNE N V lam T C kl kw) :
    0 ≤ kl ∧ 0 ≤ kw ∧
    (∀ y, 0 ≤ y →
      V * (1 - (((N : ℝ) - 1) * kl) / (y + ((N : ℝ) - 1) * kl) * Real.exp (-(y * lam * T)))
        - C y ≤
      V * (1 - (((N : ℝ) - 1) * kl) / (kw + ((N : ℝ) - 1) * kl) * Real.exp (-(kw * lam * T)))
        - C kw) ∧
    (∀ y, 0 ≤ y →
      V * (y / (kw + (y + ((N : ℝ) - 2) * kl)) * Real.exp (-(kw * lam * T))) - C y ≤
      V * (kl / (kw + (kl + ((N : ℝ) - 2) * kl)) * Real.exp (-(kw * lam * T))) - C kl) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hw := h i0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hw.1 i1; simpa [raceProfile, h10] using this
  · have := hw.1 i0; simpa [raceProfile] using this
  · intro y hy
    have := hw.2 i0 y (mem_Ici.mpr hy)
    rwa [race_winner_dev, race_winner_at] at this
  · intro y hy
    have := hw.2 i1 y (mem_Ici.mpr hy)
    rwa [race_loser_dev _ _ _ _ _ _ h10, race_loser_at _ _ _ _ _ _ h10] at this

lemma race_kl_pos {N : ℕ} (hN : 3 ≤ N) {V lam T : ℝ} (hV : 0 < V) {kl kw : ℝ}
    (h : IsSymRaceNE N V lam T C kl kw) : 0 < kl := by
  obtain ⟨hkl, hkw, hW, hL⟩ := race_facts hC hN h
  rcases hkl.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  subst heq
  have h1 := hW 0 le_rfl
  simp only [mul_zero, add_zero, div_zero, zero_div, zero_mul, sub_zero, mul_one] at h1
  have hkw0 : kw = 0 := by
    by_contra hne
    have hpos : 0 < kw := lt_of_le_of_ne hkw (Ne.symm hne)
    have := hC.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hkw) hpos
    linarith
  subst hkw0
  obtain ⟨y, hy, hCy⟩ := cost_small hC hV
  have h2 := hL y hy.le
  simp only [mul_zero, add_zero, zero_add, zero_mul, neg_zero, Real.exp_zero, mul_one,
    div_zero, zero_div] at h2
  rw [div_self hy.ne'] at h2
  linarith

lemma race_foc_loser {N : ℕ} (hN : 3 ≤ N) {V lam T : ℝ} (hV : 0 < V) {kl kw : ℝ}
    (h : IsSymRaceNE N V lam T C kl kw) :
    derivWithin C (Ici 0) kl = V * ((kw + ((N : ℝ) - 2) * kl) /
      (kw + (kl + ((N : ℝ) - 2) * kl)) ^ 2 * Real.exp (-(kw * lam * T))) := by
  obtain ⟨hkl, hkw, hW, hL⟩ := race_facts hC hN h
  have hklp := race_kl_pos hC hN hV h
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set c := ((N : ℝ) - 2) * kl with hc
  have hcp : 0 < c := by rw [hc]; nlinarith
  set E := Real.exp (-(kw * lam * T))
  have hne : kw + (kl + c) ≠ 0 := by linarith
  have hd : HasDerivAt (fun y => V * (y / (kw + (y + c)) * E) - C y)
      (V * ((1 * (kw + (kl + c)) - kl * (0 + (1 + 0))) / (kw + (kl + c)) ^ 2 * E)
        - derivWithin C (Ici 0) kl) kl := by
    apply HasDerivAt.sub _ (cost_hasDerivAt hC hklp)
    apply HasDerivAt.const_mul
    apply HasDerivAt.mul_const
    exact (hasDerivAt_id kl).div
      ((hasDerivAt_const kl kw).add ((hasDerivAt_id kl).add (hasDerivAt_const kl c))) hne
  have := foc_of_max hklp hL hd
  have e : (1 * (kw + (kl + c)) - kl * (0 + (1 + 0))) = kw + c := by ring
  rw [e] at this
  linarith

lemma race_foc_winner {N : ℕ} (hN : 3 ≤ N) {V lam T : ℝ} (hV : 0 < V) {kl kw : ℝ}
    (h : IsSymRaceNE N V lam T C kl kw) (hkw : 0 < kw) :
    derivWithin C (Ici 0) kw = V * ((((N : ℝ) - 1) * kl) / (kw + ((N : ℝ) - 1) * kl) ^ 2 *
      Real.exp (-(kw * lam * T)) + (((N : ℝ) - 1) * kl) / (kw + ((N : ℝ) - 1) * kl) *
      Real.exp (-(kw * lam * T)) * (lam * T)) := by
  obtain ⟨hkl, -, hW, hL⟩ := race_facts hC hN h
  have hklp := race_kl_pos hC hN hV h
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set L := ((N : ℝ) - 1) * kl with hLdef
  have hLp : 0 < L := by rw [hLdef]; nlinarith
  have hne : kw + L ≠ 0 := by linarith
  have hexp : HasDerivAt (fun y => Real.exp (-(y * lam * T)))
      (Real.exp (-(kw * lam * T)) * (-(1 * lam * T))) kw := by
    have := ((((hasDerivAt_id kw).mul_const lam).mul_const T).neg).exp
    simpa using this
  have hd : HasDerivAt (fun y => V * (1 - L / (y + L) * Real.exp (-(y * lam * T))) - C y)
      (V * (0 - ((0 * (kw + L) - L * 1) / (kw + L) ^ 2 * Real.exp (-(kw * lam * T)) +
        L / (kw + L) * (Real.exp (-(kw * lam * T)) * (-(1 * lam * T)))))
        - derivWithin C (Ici 0) kw) kw := by
    apply HasDerivAt.sub _ (cost_hasDerivAt hC hkw)
    apply HasDerivAt.const_mul
    apply HasDerivAt.sub (hasDerivAt_const kw (1 : ℝ))
    apply HasDerivAt.mul _ hexp
    exact (hasDerivAt_const kw L).div ((hasDerivAt_id kw).add_const L) hne
  have := foc_of_max hkw hW hd
  have e : V * (0 - ((0 * (kw + L) - L * 1) / (kw + L) ^ 2 * Real.exp (-(kw * lam * T)) +
        L / (kw + L) * (Real.exp (-(kw * lam * T)) * (-(1 * lam * T))))) =
      V * (L / (kw + L) ^ 2 * Real.exp (-(kw * lam * T)) + L / (kw + L) *
        Real.exp (-(kw * lam * T)) * (lam * T)) := by ring
  rw [e] at this
  linarith

lemma race_kw_pos {N : ℕ} (hN : 3 ≤ N) {V lam T : ℝ} (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) {kl kw : ℝ}
    (h : IsSymRaceNE N V lam T C kl kw) : 0 < kw := by
  obtain ⟨hkl, hkw, hW, hL⟩ := race_facts hC hN h
  have hklp := race_kl_pos hC hN hV h
  rcases hkw.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  subst heq
  have hfoc := race_foc_loser hC hN hV h
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set n := (N : ℝ) with hn
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add] at hfoc
  -- deviation of the winner to a small y
  set y := kl / (2 * n) with hy
  have hyp : 0 < y := by rw [hy]; positivity
  have hykl : y ≤ kl := by
    rw [hy, div_le_iff₀ (by positivity)]; nlinarith
  have h0 := hW 0 le_rfl
  have h1 := hW y hyp.le
  set L := (n - 1) * kl with hLdef
  have hLp : 0 < L := by rw [hLdef]; nlinarith
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add] at h0
  rw [div_self hLp.ne'] at h0
  -- the deviation payoff at 0 is `-C 0`; at `y` it is at least `V y/(y+L) - C y`
  have hEle : Real.exp (-(y * lam * T)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := mul_pos (mul_pos hyp hlam) hT; linarith
  have hfrac : 0 ≤ L / (y + L) := by positivity
  have hdev : V * (y / (y + L)) - C y ≤
      V * (1 - L / (y + L) * Real.exp (-(y * lam * T))) - C y := by
    have : 1 - L / (y + L) ≤ 1 - L / (y + L) * Real.exp (-(y * lam * T)) := by
      nlinarith
    have e : y / (y + L) = 1 - L / (y + L) := by field_simp; ring
    rw [e]; nlinarith
  -- convexity bound C y - C 0 ≤ C'(y) y ≤ C'(kl) y
  have hsl := cost_slope_le hC le_rfl hyp
  have hmono := cost_deriv_mono hC (mem_Ici.mpr hyp.le) (mem_Ici.mpr hklp.le) hykl
  have hCpos : 0 ≤ derivWithin C (Ici 0) kl := by
    rw [hfoc]; have : 0 < (n - 2) * kl := by nlinarith
    positivity
  -- key: C'(kl) (y + L) < V
  have hkey : derivWithin C (Ici 0) kl * (y + L) < V := by
    rw [hfoc]
    have e1 : (n - 2) * kl / (kl + (n - 2) * kl) ^ 2 = (n - 2) / ((n - 1) ^ 2 * kl) := by
      field_simp; ring
    rw [e1, hLdef, hy]
    rw [show V * ((n - 2) / ((n - 1) ^ 2 * kl)) * (kl / (2 * n) + (n - 1) * kl)
        = V * ((n - 2) * (1 / (2 * n) + (n - 1)) / (n - 1) ^ 2) by field_simp]
    have hq : (n - 2) * (1 / (2 * n) + (n - 1)) / (n - 1) ^ 2 < 1 := by
      rw [div_lt_one (by nlinarith)]
      have : (n - 2) * (1 / (2 * n)) < n - 1 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
      nlinarith
    nlinarith
  have hgain : C y - C 0 < V * (y / (y + L)) := by
    have hyL : 0 < y + L := by linarith
    have : derivWithin C (Ici 0) kl * y < V * (y / (y + L)) := by
      have e : V * (y / (y + L)) - derivWithin C (Ici 0) kl * y =
          y * (V - derivWithin C (Ici 0) kl * (y + L)) / (y + L) := by
        field_simp
      have : 0 < y * (V - derivWithin C (Ici 0) kl * (y + L)) / (y + L) := by
        apply div_pos _ hyL; apply mul_pos hyp; linarith
      linarith
    nlinarith
  have hr : V * (1 - L / (0 + L) * Real.exp (-(0 * lam * T))) - C 0 = -C 0 := by
    simp [div_self hLp.ne']
  linarith

lemma race_kl_lt_kw {N : ℕ} (hN : 3 ≤ N) {V lam T : ℝ} (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) {kl kw : ℝ}
    (h : IsSymRaceNE N V lam T C kl kw) : kl < kw := by
  have hklp := race_kl_pos hC hN hV h
  have hkwp := race_kw_pos hC hN hV hlam hT h
  have hl := race_foc_loser hC hN hV h
  have hw := race_foc_winner hC hN hV h hkwp
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  by_contra hcon
  push Not at hcon
  have hmono := cost_deriv_mono hC (mem_Ici.mpr hkwp.le) (mem_Ici.mpr hklp.le) hcon
  set n := (N : ℝ)
  set E := Real.exp (-(kw * lam * T)) with hE
  have hEp : 0 < E := Real.exp_pos _
  set K := kw + (n - 1) * kl with hK
  have hKp : 0 < K := by rw [hK]; nlinarith
  have e1 : kw + (kl + (n - 2) * kl) = K := by rw [hK]; ring
  rw [e1] at hl
  -- C'(kw) - C'(kl) = V E ((kl - kw)/K^2 + (n-1) kl lam T / K) > 0
  have hdiff : derivWithin C (Ici 0) kw - derivWithin C (Ici 0) kl =
      V * E * ((kl - kw) / K ^ 2 + (n - 1) * kl / K * (lam * T)) := by
    rw [hw, hl]; ring
  have hpos : 0 < V * E * ((kl - kw) / K ^ 2 + (n - 1) * kl / K * (lam * T)) := by
    have h1 : 0 ≤ (kl - kw) / K ^ 2 := div_nonneg (by linarith) (by positivity)
    have h2 : 0 < (n - 1) * kl / K * (lam * T) := by
      have : 0 < (n - 1) * kl := by nlinarith
      positivity
    positivity
  linarith

end

theorem main (N : ℕ) (hN : 3 ≤ N) (V lam T : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (C : ℝ → ℝ) (hC : IsLatencyCost C) (k kl kw : ℝ)
    (hk : IsSymBaselineNE N V C k) (hrace : IsSymRaceNE N V lam T C kl kw) :
    kw + ((N : ℝ) - 1) * kl < (N : ℝ) * k := by
  have hkp := baseline_pos hC hN hV hk
  have hklp := race_kl_pos hC hN hV hrace
  have hkwp := race_kw_pos hC hN hV hlam hT hrace
  have hlt := race_kl_lt_kw hC hN hV hlam hT hrace
  have hb := baseline_foc hC hN hV hk
  have hl := race_foc_loser hC hN hV hrace
  have hw := race_foc_winner hC hN hV hrace hkwp
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set n := (N : ℝ) with hn
  set D := derivWithin C (Ici 0) with hD
  set E := Real.exp (-(kw * lam * T)) with hE
  have hEp : 0 < E := Real.exp_pos _
  set K := kw + (n - 1) * kl with hK
  have hKp : 0 < K := by rw [hK]; nlinarith
  have e1 : kw + (kl + (n - 2) * kl) = K := by rw [hK]; ring
  rw [e1] at hl
  -- (1): combined first-order condition
  have hsum : D kw + (n - 1) * D kl = V * E * (n - 1) * (1 + kl * lam * T) / K := by
    rw [hw, hl]; field_simp; ring
  have hDkl : 0 < D kl := by
    rw [hl]
    have : 0 < kw + (n - 2) * kl := by nlinarith
    positivity
  have hDkw : 0 < D kw := by
    rw [hw]; have : 0 < (n - 1) * kl := by nlinarith
    positivity
  -- (5): E (1 + kl λ T) < 1
  have h5 : E * (1 + kl * lam * T) < 1 := by
    have ha : kl * lam * T < kw * lam * T := by
      have := mul_pos hlam hT
      nlinarith
    have hle : 1 + kw * lam * T ≤ Real.exp (kw * lam * T) := by
      have := Real.add_one_le_exp (kw * lam * T); linarith
    have : E * Real.exp (kw * lam * T) = 1 := by
      rw [hE, ← Real.exp_add]; simp
    nlinarith
  -- baseline FOC: D k = V (n-1)/(n^2 k)
  have hbk : D k = V * (n - 1) / (n ^ 2 * k) := by
    have hnp : 0 < n := by linarith
    rw [hb, show k + (n - 1) * k = n * k by ring]; field_simp
  by_contra hcon
  push Not at hcon
  set m := K / n with hm
  have hnp : 0 < n := by linarith
  have hmk : k ≤ m := by rw [hm, le_div_iff₀ hnp]; linarith
  have hmp : 0 < m := lt_of_lt_of_le hkp hmk
  have hDm : D k ≤ D m := cost_deriv_mono hC (mem_Ici.mpr hkp.le) (mem_Ici.mpr hmp.le) hmk
  have hDkpos : 0 < D k := by
    rw [hbk]
    have : 0 < n - 1 := by linarith
    positivity
  have hDmpos : 0 < D m := lt_of_lt_of_le hDkpos hDm
  -- lower bound: D m ≥ V (n-1)/(n K)
  have hlow : V * (n - 1) / (n * K) ≤ D m := by
    refine le_trans ?_ hDm
    rw [hbk]
    have : 0 < n - 1 := by linarith
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  -- (2): log-convexity
  have hw1 : 1 / n + (n - 1) / n = 1 := by
    rw [← add_div, add_sub_cancel, div_self hnp.ne']
  have hlog := hC.2.2.2.2.2.2 (mem_Ioi.mpr hkwp) (mem_Ioi.mpr hklp)
    (show (0 : ℝ) ≤ 1 / n by positivity) (div_nonneg (by linarith) hnp.le) hw1
  have hmeq : (1 / n) • kw + ((n - 1) / n) • kl = m := by
    rw [hm, hK]; simp only [smul_eq_mul]; field_simp
  rw [hmeq] at hlog
  simp only [smul_eq_mul] at hlog
  have h2 : D m ≤ D kw ^ (1 / n) * D kl ^ ((n - 1) / n) := by
    rw [Real.rpow_def_of_pos hDkw, Real.rpow_def_of_pos hDkl, ← Real.exp_add]
    calc D m = Real.exp (Real.log (D m)) := (Real.exp_log hDmpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  -- (3): weighted AM-GM
  have h3 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / n) (w₂ := (n - 1) / n)
    (p₁ := D kw) (p₂ := D kl) (by positivity) (div_nonneg (by linarith) hnp.le)
    hDkw.le hDkl.le hw1
  have h4 : D m < V * (n - 1) / (n * K) := by
    have : 1 / n * D kw + (n - 1) / n * D kl = (D kw + (n - 1) * D kl) / n := by
      field_simp
    rw [this, hsum] at h3
    have hrhs : V * E * (n - 1) * (1 + kl * lam * T) / K / n < V * (n - 1) / (n * K) := by
      rw [div_div, show K * n = n * K by ring]
      apply div_lt_div_of_pos_right _ (by positivity)
      have : 0 < V * (n - 1) := by
        have : 0 < n - 1 := by linarith
        positivity
      calc V * E * (n - 1) * (1 + kl * lam * T) = (V * (n - 1)) * (E * (1 + kl * lam * T)) := by
            ring
        _ < (V * (n - 1)) * 1 := mul_lt_mul_of_pos_left h5 this
        _ = V * (n - 1) := by ring
    linarith
  linarith

end TimePriorityAuction.Aux34

open TimePriorityAuction in
theorem solution (N : ℕ) (hN : 3 ≤ N) (V lam T : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (C : ℝ → ℝ) (hC : IsLatencyCost C) (k kl kw : ℝ)
    (hk : IsSymBaselineNE N V C k) (hrace : IsSymRaceNE N V lam T C kl kw) :
    kw + ((N : ℝ) - 1) * kl < (N : ℝ) * k :=
  TimePriorityAuction.Aux34.main N hN V lam T hV hlam hT C hC k kl kw hk hrace
