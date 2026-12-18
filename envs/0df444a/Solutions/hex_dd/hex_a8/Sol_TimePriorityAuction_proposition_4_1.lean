-- Prove2me | solution 1 for TimePriorityAuction.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:07:41.706168+00:00
-- url     : https://prove2.me/submissions/b7556b56-4e10-496a-9f1a-467712c0bb6d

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


lemma linear_derivWithin {c x : ℝ} (hx : 0 ≤ x) :
    derivWithin (fun y => c * y) (Ici 0) x = c := by
  have h : HasDerivAt (fun y => c * y) (c * 1) x := (hasDerivAt_id x).const_mul c
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x (mem_Ici.mpr hx))]
  ring

lemma linear_isLatencyCost {c : ℝ} (hc : 0 < c) : IsLatencyCost (fun y => c * y) := by
  have hD : EqOn (derivWithin (fun y => c * y) (Ici 0)) (fun _ => c) (Ici 0) :=
    fun x hx => linear_derivWithin hx
  refine ⟨fun x hx => by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact (differentiable_id.const_mul c).differentiableOn
  · exact (differentiableOn_const c).congr hD
  · intro x _ y _ hxy; exact mul_lt_mul_of_pos_left hxy hc
  · exact (LinearMap.mul ℝ ℝ c).convexOn (convex_Ici 0)
  · have : EqOn (fun x => Real.log (derivWithin (fun y => c * y) (Ici 0) x))
        (fun _ => Real.log c) (Ioi 0) := fun x hx => by
      simp only; rw [linear_derivWithin (le_of_lt hx)]
    exact (convexOn_const (Real.log c) (convex_Ioi 0)).congr this.symm

/-- Loser deviation inequality at a solution of the loser FOC (linear cost). -/
lemma loser_dev_le {V c E kl B y : ℝ} (hV : 0 < V) (hE : 0 < E) (hkl : 0 < kl) (hB : 0 < B)
    (hy : 0 ≤ y) (hfoc : c = V * (B / (kl + B) ^ 2 * E)) :
    V * (y / (y + B) * E) - c * y ≤ V * (kl / (kl + B) * E) - c * kl := by
  have h1 : 0 < kl + B := by linarith
  have h2 : 0 < y + B := by linarith
  have key : V * (kl / (kl + B) * E) - c * kl - (V * (y / (y + B) * E) - c * y) =
      V * E * B * (kl - y) ^ 2 / ((kl + B) ^ 2 * (y + B)) := by
    rw [hfoc]; field_simp; ring
  have : 0 ≤ V * E * B * (kl - y) ^ 2 / ((kl + B) ^ 2 * (y + B)) := by positivity
  linarith

/-- Winner deviation inequality at a solution of the winner FOC (linear cost). -/
lemma winner_dev_le {V c a L x y : ℝ} (hV : 0 < V) (ha : 0 ≤ a) (hL : 0 < L) (hx : 0 ≤ x)
    (hy : 0 ≤ y)
    (hfoc : c = V * (L / (x + L) ^ 2 * Real.exp (-(x * a)) +
      L / (x + L) * Real.exp (-(x * a)) * a)) :
    V * (1 - L / (y + L) * Real.exp (-(y * a))) - c * y ≤
      V * (1 - L / (x + L) * Real.exp (-(x * a))) - c * x := by
  set P := x + L with hP
  have hPp : 0 < P := by linarith
  set d := y - x with hd
  have hyL : y + L = P + d := by rw [hP, hd]; ring
  have hPd : 0 < P + d := by rw [← hyL]; linarith
  have hexp : Real.exp (-(y * a)) = Real.exp (-(x * a)) * Real.exp (-(a * d)) := by
    rw [← Real.exp_add]; congr 1; rw [hd]; ring
  set E := Real.exp (-(x * a)) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hlow : 1 - a * d ≤ Real.exp (-(a * d)) := by
    have := Real.add_one_le_exp (-(a * d)); linarith
  -- e^{-ad}/(P+d) ≥ (1 - ad)/(P+d) ≥ (1/P)(1 - d/P - a d)
  have h1 : (1 - a * d) / (P + d) ≤ Real.exp (-(a * d)) / (P + d) :=
    div_le_div_of_nonneg_right hlow hPd.le
  have h2 : (1 / P) * (1 - d / P - a * d) ≤ (1 - a * d) / (P + d) := by
    have key : (1 - a * d) / (P + d) - (1 / P) * (1 - d / P - a * d) =
        d ^ 2 * (1 + a * P) / (P ^ 2 * (P + d)) := by
      field_simp; ring
    have : 0 ≤ d ^ 2 * (1 + a * P) / (P ^ 2 * (P + d)) := by positivity
    linarith
  have h3 : E * ((1 / P) * (1 - d / P - a * d)) ≤ E * (Real.exp (-(a * d)) / (P + d)) :=
    mul_le_mul_of_nonneg_left (h2.trans h1) hEp.le
  have h4 : V * L * (E * ((1 / P) * (1 - d / P - a * d))) = V * (L / P * E) - c * d := by
    rw [hfoc]; field_simp; ring
  have h5 : L / (y + L) * Real.exp (-(y * a)) = L * (E * (Real.exp (-(a * d)) / (P + d))) := by
    rw [hyL, hexp]; ring
  have h6 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos hV hL))
  rw [h5]
  have hxd : x = y - d := by rw [hd]; ring
  rw [hxd]
  nlinarith


/-- Existence of a solution of both linear-cost first-order conditions, parametrized by total
effort `K`. -/
lemma exists_foc_solution {N : ℕ} (hN : 3 ≤ N) {V c lam T : ℝ} (hV : 0 < V) (hc : 0 < c)
    (hlam : 0 < lam) (hT : 0 < T) :
    ∃ kl kw : ℝ, 0 < kl ∧ 0 < kw ∧
      c = V * ((kw + ((N : ℝ) - 2) * kl) / (kl + (kw + ((N : ℝ) - 2) * kl)) ^ 2 *
        Real.exp (-(kw * (lam * T)))) ∧
      c = V * (((N : ℝ) - 1) * kl / (kw + ((N : ℝ) - 1) * kl) ^ 2 * Real.exp (-(kw * (lam * T)))
        + ((N : ℝ) - 1) * kl / (kw + ((N : ℝ) - 1) * kl) * Real.exp (-(kw * (lam * T))) *
          (lam * T)) := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set n := (N : ℝ) with hn
  set τ := lam * T with hτ
  have hτp : 0 < τ := mul_pos hlam hT
  have hn1 : 0 < n - 1 := by linarith
  let Dn : ℝ → ℝ := fun K => n + (n - 1) * τ * K
  let klf : ℝ → ℝ := fun K => K / Dn K
  let kwf : ℝ → ℝ := fun K => K * (1 + (n - 1) * τ * K) / Dn K
  let G : ℝ → ℝ := fun K => V * (n - 1) * (1 + τ * K) / (K * Dn K) * Real.exp (-(kwf K * τ))
  have hDn : ∀ K, 0 ≤ K → 0 < Dn K := fun K hK => by
    show 0 < n + (n - 1) * τ * K; positivity
  -- continuity
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn G (Icc a b) := by
    intro a b ha x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : n + (n - 1) * τ * x ≠ 0 := (hDn x hx0.le).ne'
    have h2 : x * (n + (n - 1) * τ * x) ≠ 0 := mul_ne_zero hx0.ne' h1
    apply ContinuousAt.continuousWithinAt
    show ContinuousAt (fun K => V * (n - 1) * (1 + τ * K) / (K * (n + (n - 1) * τ * K)) *
      Real.exp (-(K * (1 + (n - 1) * τ * K) / (n + (n - 1) * τ * K) * τ))) x
    fun_prop (disch := assumption)
  -- lower point
  set K₁ := min (1 / (2 * τ)) (V * (n - 1) / (4 * n * c)) with hK₁
  have hK₁p : 0 < K₁ := lt_min (by positivity) (by positivity)
  have hG1 : c < G K₁ := by
    have hD := hDn K₁ hK₁p.le
    have hkw : kwf K₁ ≤ K₁ := by
      show K₁ * (1 + (n - 1) * τ * K₁) / Dn K₁ ≤ K₁
      rw [div_le_iff₀ hD]; show _ ≤ K₁ * (n + (n - 1) * τ * K₁)
      have : 0 < K₁ := hK₁p
      nlinarith
    have hexp : 1 / 2 ≤ Real.exp (-(kwf K₁ * τ)) := by
      have h1 : τ * K₁ ≤ 1 / 2 := by
        have := min_le_left (1 / (2 * τ)) (V * (n - 1) / (4 * n * c))
        rw [← hK₁] at this
        calc τ * K₁ ≤ τ * (1 / (2 * τ)) := mul_le_mul_of_nonneg_left this hτp.le
          _ = 1 / 2 := by field_simp
      have h2 := Real.add_one_le_exp (-(kwf K₁ * τ))
      have h3 : kwf K₁ * τ ≤ K₁ * τ := mul_le_mul_of_nonneg_right hkw hτp.le
      nlinarith
    have hrat : 1 / n ≤ (1 + τ * K₁) / Dn K₁ := by
      rw [div_le_div_iff₀ (by linarith) hD]; show _ ≤ (1 + τ * K₁) * n
      nlinarith [mul_pos hτp hK₁p]
    have hK1le : K₁ ≤ V * (n - 1) / (4 * n * c) := min_le_right _ _
    have : G K₁ = V * (n - 1) / K₁ * ((1 + τ * K₁) / Dn K₁) * Real.exp (-(kwf K₁ * τ)) := by
      show V * (n - 1) * (1 + τ * K₁) / (K₁ * Dn K₁) * _ = _
      field_simp
    rw [this]
    have hA : 0 < V * (n - 1) / K₁ := by positivity
    have hB : V * (n - 1) / K₁ * (1 / n) * (1 / 2) ≤
        V * (n - 1) / K₁ * ((1 + τ * K₁) / Dn K₁) * Real.exp (-(kwf K₁ * τ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hrat hA.le) hexp (by norm_num)
      positivity
    have hC2 : 2 * c ≤ V * (n - 1) / K₁ * (1 / n) * (1 / 2) := by
      have e : V * (n - 1) / K₁ * (1 / n) * (1 / 2) = V * (n - 1) / (2 * n * K₁) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hK1le
      nlinarith
    linarith
  -- upper point
  set K₂ := K₁ + 1 / τ + 4 * V / c with hK₂
  have hK12 : K₁ ≤ K₂ := by
    have : 0 < 1 / τ + 4 * V / c := by positivity
    linarith
  have hK₂p : 0 < K₂ := lt_of_lt_of_le hK₁p hK12
  have hG2 : G K₂ < c := by
    have hD := hDn K₂ hK₂p.le
    have hτK : 1 ≤ τ * K₂ := by
      have : 1 / τ ≤ K₂ := by
        have : 0 < 4 * V / c := by positivity
        linarith
      rw [div_le_iff₀ hτp] at this; linarith
    have hK4 : 4 * V / c ≤ K₂ := by
      have : 0 < 1 / τ := by positivity
      linarith
    have hexp : Real.exp (-(kwf K₂ * τ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ kwf K₂ := by
        show 0 ≤ K₂ * (1 + (n - 1) * τ * K₂) / Dn K₂
        apply div_nonneg _ hD.le
        have : 0 ≤ (n - 1) * τ * K₂ := by positivity
        nlinarith
      nlinarith
    have hrat : V * (n - 1) * (1 + τ * K₂) / (K₂ * Dn K₂) ≤ 2 * V / K₂ := by
      rw [div_le_div_iff₀ (by positivity) hK₂p]
      show V * (n - 1) * (1 + τ * K₂) * K₂ ≤ 2 * V * (K₂ * (n + (n - 1) * τ * K₂))
      have h1 : V * (n - 1) * (1 + τ * K₂) ≤ V * (n - 1) * (2 * (τ * K₂)) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 0 < V * K₂ := by positivity
      nlinarith [mul_pos h2 hn1]
    have h2V : 2 * V / K₂ ≤ c / 2 := by
      rw [div_le_iff₀ hK₂p]
      rw [div_le_iff₀ hc] at hK4
      nlinarith
    have hpos : 0 ≤ V * (n - 1) * (1 + τ * K₂) / (K₂ * Dn K₂) := by positivity
    show V * (n - 1) * (1 + τ * K₂) / (K₂ * Dn K₂) * Real.exp (-(kwf K₂ * τ)) < c
    nlinarith
  -- intermediate value theorem
  obtain ⟨K, hKmem, hGK⟩ := intermediate_value_Icc' hK12 (hcont K₁ K₂ hK₁p)
    (show c ∈ Icc (G K₂) (G K₁) from ⟨hG2.le, hG1.le⟩)
  have hKp : 0 < K := lt_of_lt_of_le hK₁p hKmem.1
  have hD := hDn K hKp.le
  refine ⟨klf K, kwf K, by positivity, ?_, ?_, ?_⟩
  · show 0 < K * (1 + (n - 1) * τ * K) / Dn K
    have : 0 < (n - 1) * τ * K := by positivity
    positivity
  · rw [← hGK]
    show V * (n - 1) * (1 + τ * K) / (K * Dn K) * Real.exp (-(kwf K * τ)) =
      V * ((kwf K + (n - 2) * klf K) / (klf K + (kwf K + (n - 2) * klf K)) ^ 2 *
        Real.exp (-(kwf K * τ)))
    have hD' : n + (n - 1) * τ * K ≠ 0 := hD.ne'
    have e1 : klf K + (kwf K + (n - 2) * klf K) = K := by
      simp only [kwf, klf, Dn]; field_simp; ring
    have e2 : kwf K + (n - 2) * klf K = K * (n - 1) * (1 + τ * K) / Dn K := by
      simp only [kwf, klf, Dn]; field_simp; ring
    rw [e1, e2]
    field_simp
  · rw [← hGK]
    show V * (n - 1) * (1 + τ * K) / (K * Dn K) * Real.exp (-(kwf K * τ)) =
      V * ((n - 1) * klf K / (kwf K + (n - 1) * klf K) ^ 2 * Real.exp (-(kwf K * τ)) +
        (n - 1) * klf K / (kwf K + (n - 1) * klf K) * Real.exp (-(kwf K * τ)) * τ)
    have hD' : n + (n - 1) * τ * K ≠ 0 := hD.ne'
    have e3 : kwf K + (n - 1) * klf K = K := by
      simp only [kwf, klf, Dn]; field_simp; ring
    rw [e3]
    simp only [klf, Dn]
    field_simp


lemma race_NE_of_foc {N : ℕ} (hN : 3 ≤ N) {V c lam T kl kw : ℝ} (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (hkl : 0 < kl) (hkw : 0 < kw)
    (hFl : c = V * ((kw + ((N : ℝ) - 2) * kl) / (kl + (kw + ((N : ℝ) - 2) * kl)) ^ 2 *
        Real.exp (-(kw * (lam * T)))))
    (hFw : c = V * (((N : ℝ) - 1) * kl / (kw + ((N : ℝ) - 1) * kl) ^ 2 *
        Real.exp (-(kw * (lam * T))) + ((N : ℝ) - 1) * kl / (kw + ((N : ℝ) - 1) * kl) *
        Real.exp (-(kw * (lam * T))) * (lam * T))) :
    IsSymRaceNE N V lam T (fun x => c * x) kl kw := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  intro w
  refine ⟨fun i => ?_, fun i y hy => ?_⟩
  · simp only [raceProfile, Set.mem_Ici]; split_ifs <;> positivity
  have hy0 : 0 ≤ y := hy
  by_cases hi : i = w
  · subst hi
    rw [race_winner_dev, race_winner_at]
    have hL : 0 < ((N : ℝ) - 1) * kl := by nlinarith
    have := winner_dev_le (a := lam * T) hV (mul_pos hlam hT).le hL hkw.le hy0 hFw
    simpa only [mul_assoc] using this
  · rw [race_loser_dev _ _ _ _ _ _ hi, race_loser_at _ _ _ _ _ _ hi]
    have e : ∀ z, kw + (z + ((N : ℝ) - 2) * kl) = z + (kw + ((N : ℝ) - 2) * kl) := by
      intro z; ring
    rw [e y, e kl, mul_assoc kw lam T]
    have hB : 0 < kw + ((N : ℝ) - 2) * kl := by nlinarith
    exact loser_dev_le hV (Real.exp_pos _) hkl hB hy0 hFl

theorem main41 (N : ℕ) (hN : 3 ≤ N) (v g r lam T : ℝ) (hv : 0 < v) (hg0 : 0 < g)
    (hgv : g < v) (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) (hT : 0 < T) :
    let V := v - (1 - r) * g
    let C := r * g
    (∃ kl kw : ℝ, IsSymRaceNE N V lam T (fun x => C * x) kl kw) ∧
    ∀ k : ℝ, IsSymBaselineNE N V (fun x => C * x) k →
      ∀ kl kw : ℝ, IsSymRaceNE N V lam T (fun x => C * x) kl kw →
        kw + ((N : ℝ) - 1) * kl < (N : ℝ) * k ∧
        V - (N : ℝ) * baselineValue N V (fun x => C * x) k <
          V - (N : ℝ) * raceLoserValue N V lam T (fun x => C * x) kl kw := by
  intro V C
  have hV : 0 < V := by show 0 < v - (1 - r) * g; nlinarith
  have hC : 0 < C := mul_pos hr0 hg0
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hcost := linear_isLatencyCost hC
  refine ⟨?_, ?_⟩
  · obtain ⟨kl, kw, hkl, hkw, hFl, hFw⟩ := exists_foc_solution hN hV hC hlam hT
    exact ⟨kl, kw, race_NE_of_foc hN hV hlam hT hkl hkw hFl hFw⟩
  intro k hk kl kw hrace
  refine ⟨main N hN V lam T hV hlam hT _ hcost k kl kw hk hrace, ?_⟩
  have hkp := baseline_pos hcost hN hV hk
  have hklp := race_kl_pos hcost hN hV hrace
  have hkwp := race_kw_pos hcost hN hV hlam hT hrace
  have hlt := race_kl_lt_kw hcost hN hV hlam hT hrace
  have hb := baseline_foc hcost hN hV hk
  have hl := race_foc_loser hcost hN hV hrace
  rw [linear_derivWithin hkp.le] at hb
  rw [linear_derivWithin hklp.le] at hl
  set n := (N : ℝ) with hn
  have hnp : 0 < n := by linarith
  -- baseline value is V / n^2
  have hbv : baselineValue N V (fun x => C * x) k = V / n ^ 2 := by
    unfold baselineValue
    have hC' : C = V * (n - 1) / (n ^ 2 * k) := by
      rw [hb, show k + (n - 1) * k = n * k by ring]; field_simp
    simp only
    rw [hC']; field_simp; ring
  -- loser value is V E (kl/K)^2 < V / n^2
  set E := Real.exp (-(kw * lam * T)) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hE1 : E < 1 := by
    rw [hE, Real.exp_lt_one_iff]; have := mul_pos (mul_pos hkwp hlam) hT; linarith
  set K := kw + (n - 1) * kl with hK
  have hKp : 0 < K := by rw [hK]; nlinarith
  have e1 : kw + (kl + (n - 2) * kl) = K := by rw [hK]; ring
  rw [e1] at hl
  have hlv : raceLoserValue N V lam T (fun x => C * x) kl kw = V * E * (kl / K) ^ 2 := by
    unfold raceLoserValue
    simp only
    rw [← hE, ← hK, hl]; field_simp; ring
  have hnk : n * kl < K := by rw [hK]; linarith
  have hsq : (kl / K) ^ 2 < 1 / n ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < n * kl := by positivity
    nlinarith
  have : raceLoserValue N V lam T (fun x => C * x) kl kw < V / n ^ 2 := by
    rw [hlv]
    have h1 : V * E * (kl / K) ^ 2 < V * 1 * (kl / K) ^ 2 := by
      apply mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hE1 hV) (by positivity)
    have h2 : V * 1 * (kl / K) ^ 2 < V * (1 / n ^ 2) := by
      rw [mul_one]; exact mul_lt_mul_of_pos_left hsq hV
    calc _ < _ := h1
      _ < _ := h2
      _ = V / n ^ 2 := by ring
  rw [hbv]
  nlinarith

end TimePriorityAuction.Aux34

open TimePriorityAuction in
theorem solution (N : ℕ) (hN : 3 ≤ N) (v g r lam T : ℝ) (hv : 0 < v) (hg0 : 0 < g)
    (hgv : g < v) (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) (hT : 0 < T) :
    let V := v - (1 - r) * g
    let C := r * g
    (∃ kl kw : ℝ, IsSymRaceNE N V lam T (fun x => C * x) kl kw) ∧
    ∀ k : ℝ, IsSymBaselineNE N V (fun x => C * x) k →
      ∀ kl kw : ℝ, IsSymRaceNE N V lam T (fun x => C * x) kl kw →
        kw + ((N : ℝ) - 1) * kl < (N : ℝ) * k ∧
        V - (N : ℝ) * baselineValue N V (fun x => C * x) k <
          V - (N : ℝ) * raceLoserValue N V lam T (fun x => C * x) kl kw :=
  TimePriorityAuction.Aux34.main41 N hN v g r lam T hv hg0 hgv hr0 hr1 hlam hT
