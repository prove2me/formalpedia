-- Prove2me | solution 1 for TimePriorityAuction.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:30:27.339423+00:00
-- url     : https://prove2.me/submissions/646519f8-7c61-4af9-bde2-d708fc0331bc

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff
import Definitions.hex_e0.hex_7f.Def_TimePriorityAuction_IsTypeSymFOC

set_option autoImplicit false

namespace TimePriorityAuction.AuxMW

open Real Set Finset TimePriorityAuction


lemma sum_update_const {N : ℕ} (i : Fin N) (k y : ℝ) :
    ∑ j, Function.update (fun _ : Fin N => k) i y j = y + ((N : ℝ) - 1) * k := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
  rw [Nat.cast_sub this]; simp

lemma upd_inl_inl {n m : ℕ} (kl kw x : ℝ) (i i' : Fin n) :
    Function.update (tsProfile n m kl kw) (Sum.inl i) x (Sum.inl i') =
      Function.update (fun _ : Fin n => kw) i x i' := by
  by_cases h : i' = i
  · subst h; simp
  · rw [Function.update_of_ne (by simpa using h), Function.update_of_ne h]; rfl

lemma upd_inl_inr {n m : ℕ} (kl kw x : ℝ) (i : Fin n) (j : Fin m) :
    Function.update (tsProfile n m kl kw) (Sum.inl i) x (Sum.inr j) = kl := by
  rw [Function.update_of_ne (by simp)]; rfl

lemma upd_inr_inl {n m : ℕ} (kl kw y : ℝ) (j : Fin m) (i : Fin n) :
    Function.update (tsProfile n m kl kw) (Sum.inr j) y (Sum.inl i) = kw := by
  rw [Function.update_of_ne (by simp)]; rfl

lemma upd_inr_inr {n m : ℕ} (kl kw y : ℝ) (j j' : Fin m) :
    Function.update (tsProfile n m kl kw) (Sum.inr j) y (Sum.inr j') =
      Function.update (fun _ : Fin m => kl) j y j' := by
  by_cases h : j' = j
  · subst h; simp
  · rw [Function.update_of_ne (by simpa using h), Function.update_of_ne h]; rfl

lemma mw_winner_dev {n m : ℕ} (V C lam T kl kw x : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (Function.update (tsProfile n m kl kw) (Sum.inl i) x) =
      V * (x / (x + ((n : ℝ) - 1) * kw) * (1 - ((m : ℝ) * kl) /
        ((x + ((n : ℝ) - 1) * kw) + (m : ℝ) * kl) *
          Real.exp (-(lam * T * (x + ((n : ℝ) - 1) * kw))))) - C * x := by
  simp only [mwPayoff, upd_inl_inl, upd_inl_inr, Function.update_self, sum_update_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma mw_loser_dev {n m : ℕ} (V C lam T kl kw y : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (Function.update (tsProfile n m kl kw) (Sum.inr j) y) =
      V * (y / ((n : ℝ) * kw + (y + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * y := by
  simp only [mwPayoff, upd_inr_inl, upd_inr_inr, Function.update_self, sum_update_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma upd_inl_self {n m : ℕ} (kl kw : ℝ) (i : Fin n) :
    Function.update (tsProfile n m kl kw) (Sum.inl i) kw = tsProfile n m kl kw := by
  funext q; rcases q with i' | j
  · rw [upd_inl_inl]; by_cases h : i' = i
    · subst h; simp [tsProfile]
    · rw [Function.update_of_ne h]; rfl
  · rw [upd_inl_inr]; rfl

lemma upd_inr_self {n m : ℕ} (kl kw : ℝ) (j : Fin m) :
    Function.update (tsProfile n m kl kw) (Sum.inr j) kl = tsProfile n m kl kw := by
  funext q; rcases q with i | j'
  · rw [upd_inr_inl]; rfl
  · rw [upd_inr_inr]; by_cases h : j' = j
    · subst h; simp [tsProfile]
    · rw [Function.update_of_ne h]; rfl

lemma mw_winner_at {n m : ℕ} (V C lam T kl kw : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (tsProfile n m kl kw) =
      V * (kw / (kw + ((n : ℝ) - 1) * kw) * (1 - ((m : ℝ) * kl) /
        ((kw + ((n : ℝ) - 1) * kw) + (m : ℝ) * kl) *
          Real.exp (-(lam * T * (kw + ((n : ℝ) - 1) * kw))))) - C * kw := by
  rw [← mw_winner_dev, upd_inl_self]

lemma mw_loser_at {n m : ℕ} (V C lam T kl kw : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (tsProfile n m kl kw) =
      V * (kl / ((n : ℝ) * kw + (kl + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * kl := by
  rw [← mw_loser_dev, upd_inr_self]



/-- winner gross share as a function of own effort `x` (others' total `a`, losers' total `L`). -/
noncomputable def sw (a L τ x : ℝ) : ℝ :=
  x / (x + a) * (1 - L / ((x + a) + L) * Real.exp (-(τ * (x + a))))

noncomputable def phiW (a L τ x : ℝ) : ℝ := Real.exp (-(τ * (x + a))) / ((x + a) + L)
noncomputable def psiW (a L τ x : ℝ) : ℝ :=
  Real.exp (-(τ * (x + a))) * (τ / ((x + a) + L) + 1 / ((x + a) + L) ^ 2)
noncomputable def chiW (a L τ x : ℝ) : ℝ :=
  Real.exp (-(τ * (x + a))) * (τ ^ 2 / ((x + a) + L) + 2 * τ / ((x + a) + L) ^ 2 +
    2 / ((x + a) + L) ^ 3)

noncomputable def sw1 (a L τ x : ℝ) : ℝ :=
  a / (x + a) ^ 2 * (1 - L * phiW a L τ x) + x / (x + a) * (L * psiW a L τ x)

noncomputable def sw2 (a L τ x : ℝ) : ℝ :=
  -2 * a * (1 - L * phiW a L τ x) / (x + a) ^ 3 + 2 * a * L * psiW a L τ x / (x + a) ^ 2 -
    L * (x / (x + a)) * chiW a L τ x

lemma sw_eq (a L τ x : ℝ) : sw a L τ x = x / (x + a) * (1 - L * phiW a L τ x) := by
  unfold sw phiW; ring

section
variable {a L τ x : ℝ}

lemma hasDerivAt_expW : HasDerivAt (fun x => Real.exp (-(τ * (x + a))))
    (Real.exp (-(τ * (x + a))) * (-τ)) x := by
  have h1 : HasDerivAt (fun x => -(τ * (x + a))) (-τ) x := by
    have := (((hasDerivAt_id x).add_const a).const_mul τ).neg
    exact this.congr_deriv (by simp)
  exact h1.exp

lemma hasDerivAt_wL : HasDerivAt (fun x => (x + a) + L) 1 x := by
  simpa using ((hasDerivAt_id x).add_const a).add_const L

lemma hasDerivAt_phiW (h : 0 < (x + a) + L) :
    HasDerivAt (phiW a L τ) (-psiW a L τ x) x := by
  have h1 := (hasDerivAt_expW (a := a) (τ := τ) (x := x)).div
    (hasDerivAt_wL (a := a) (L := L) (x := x)) h.ne'
  refine h1.congr_deriv ?_
  unfold psiW
  field_simp; ring

lemma hasDerivAt_psiW (h : 0 < (x + a) + L) :
    HasDerivAt (psiW a L τ) (-chiW a L τ x) x := by
  have hd := hasDerivAt_wL (a := a) (L := L) (x := x)
  have hA := (hasDerivAt_const x τ).div hd h.ne'
  have hB := (hasDerivAt_const x (1 : ℝ)).div (hd.pow 2) (pow_ne_zero 2 h.ne')
  have := (hasDerivAt_expW (a := a) (τ := τ) (x := x)).mul (hA.add hB)
  refine this.congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  unfold chiW
  field_simp; ring

lemma hasDerivAt_xdiv (hw : 0 < x + a) :
    HasDerivAt (fun x => x / (x + a)) (a / (x + a) ^ 2) x := by
  have := (hasDerivAt_id x).div ((hasDerivAt_id x).add_const a) hw.ne'
  refine this.congr_deriv ?_
  simp

lemma hasDerivAt_sw (hw : 0 < x + a) (hL : 0 < L) :
    HasDerivAt (sw a L τ) (sw1 a L τ x) x := by
  have hwL : 0 < (x + a) + L := by linarith
  have h2 := ((hasDerivAt_phiW (τ := τ) hwL).const_mul L).const_sub 1
  have := (hasDerivAt_xdiv hw).mul h2
  have heq : sw a L τ = fun x => x / (x + a) * (1 - L * phiW a L τ x) := by
    funext y; exact sw_eq a L τ y
  rw [heq]
  refine this.congr_deriv ?_
  unfold sw1; ring

lemma hasDerivAt_sw1 (hw : 0 < x + a) (hL : 0 < L) :
    HasDerivAt (sw1 a L τ) (sw2 a L τ x) x := by
  have hwL : 0 < (x + a) + L := by linarith
  have hd : HasDerivAt (fun x => (x + a) ^ 2) (2 * (x + a) ^ 1 * 1) x :=
    ((hasDerivAt_id x).add_const a).pow 2
  have hA := (hasDerivAt_const x a).div hd (pow_ne_zero 2 hw.ne')
  have hP := ((hasDerivAt_phiW (τ := τ) hwL).const_mul L).const_sub 1
  have hQ := (hasDerivAt_psiW (τ := τ) hwL).const_mul L
  have := (hA.mul hP).add ((hasDerivAt_xdiv hw).mul hQ)
  refine this.congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  unfold sw2
  field_simp; ring

lemma sw2_nonpos (ha : 0 ≤ a) (hL : 0 < L) (hτ : 0 ≤ τ) (hx : 0 < x) :
    sw2 a L τ x ≤ 0 := by
  have hw : 0 < x + a := by linarith
  have hwL : 0 < (x + a) + L := by linarith
  set w := x + a with hwdef
  set E := Real.exp (-(τ * w)) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hE1 : E * (1 + τ * w) ≤ 1 := by
    have h := Real.add_one_le_exp (τ * w)
    have : E * Real.exp (τ * w) = 1 := by rw [hE, ← Real.exp_add]; simp
    nlinarith
  have hE1' : E ≤ 1 := by
    have : 0 ≤ τ * w := by positivity
    nlinarith
  -- L (φ + w ψ) ≤ 1
  have key : L * (phiW a L τ x + w * psiW a L τ x) ≤ 1 := by
    unfold phiW psiW
    rw [← hwdef, ← hE]
    have e : L * (E / (w + L) + w * (E * (τ / (w + L) + 1 / (w + L) ^ 2))) =
        L * (E * (1 + τ * w)) / (w + L) + L * w * E / (w + L) ^ 2 := by
      field_simp; ring
    rw [e]
    have h1 : L * (E * (1 + τ * w)) / (w + L) ≤ L / (w + L) := by
      apply div_le_div_of_nonneg_right _ hwL.le
      nlinarith
    have h2 : L * w * E / (w + L) ^ 2 ≤ L * w / (w + L) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ L * w := by positivity
      nlinarith
    have h3 : L / (w + L) + L * w / (w + L) ^ 2 ≤ 1 := by
      rw [div_add_div _ _ hwL.ne' (by positivity), div_le_one (by positivity)]
      have : (w + L) * (w + L) ^ 2 - (L * (w + L) ^ 2 + (w + L) * (L * w)) = (w + L) * w ^ 2 := by
        ring
      nlinarith [mul_nonneg hwL.le (sq_nonneg w)]
    linarith
  have hchi : 0 ≤ chiW a L τ x := by unfold chiW; positivity
  unfold sw2
  rw [← hwdef]
  have e2 : -2 * a * (1 - L * phiW a L τ x) / w ^ 3 + 2 * a * L * psiW a L τ x / w ^ 2 =
      2 * a / w ^ 3 * (L * (phiW a L τ x + w * psiW a L τ x) - 1) := by
    field_simp; ring
  rw [e2]
  have t1 : 2 * a / w ^ 3 * (L * (phiW a L τ x + w * psiW a L τ x) - 1) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
  have t2 : 0 ≤ L * (x / w) * chiW a L τ x := by positivity
  linarith

lemma sw_nonneg (ha : 0 ≤ a) (hL : 0 < L) (hτ : 0 ≤ τ) (hx : 0 ≤ x) : 0 ≤ sw a L τ x := by
  unfold sw
  apply mul_nonneg (div_nonneg hx (by linarith))
  have hwL : 0 < (x + a) + L := by linarith
  have h1 : L / ((x + a) + L) ≤ 1 := by rw [div_le_one hwL]; linarith
  have h2 : Real.exp (-(τ * (x + a))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ τ * (x + a) := by
      apply mul_nonneg hτ; linarith
    linarith
  have h3 : 0 ≤ L / ((x + a) + L) := by positivity
  nlinarith [Real.exp_pos (-(τ * (x + a)))]

end

/-- Global optimality of a critical point of the winner's payoff. -/
lemma winner_global {V C a L τ x₀ : ℝ} (hV : 0 < V) (hC : 0 < C) (ha : 0 ≤ a) (hL : 0 < L)
    (hτ : 0 ≤ τ) (hx₀ : 0 < x₀) (hfoc : C = V * sw1 a L τ x₀) :
    ∀ x, 0 ≤ x → V * sw a L τ x - C * x ≤ V * sw a L τ x₀ - C * x₀ := by
  set f : ℝ → ℝ := fun x => V * sw a L τ x - C * x with hf
  have hderiv : ∀ x, 0 < x → HasDerivAt f (V * sw1 a L τ x - C) x := by
    intro x hx
    have := ((hasDerivAt_sw (τ := τ) (by linarith : 0 < x + a) hL).const_mul V).sub
      ((hasDerivAt_id x).const_mul C)
    exact this.congr_deriv (by simp)
  have hderiv2 : ∀ x, 0 < x → HasDerivAt (fun x => V * sw1 a L τ x - C)
      (V * sw2 a L τ x) x := by
    intro x hx
    have := ((hasDerivAt_sw1 (τ := τ) (by linarith : 0 < x + a) hL).const_mul V).sub_const C
    exact this
  have hconc : ConcaveOn ℝ (Ioi 0) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0)
      (f' := fun x => V * sw1 a L τ x - C) (f'' := fun x => V * sw2 a L τ x)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx; exact (hderiv x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Ioi] at hx; exact (hderiv2 x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      exact mul_nonpos_of_nonneg_of_nonpos hV.le (sw2_nonpos ha hL hτ hx)
  have h0 : V * sw1 a L τ x₀ - C = 0 := by rw [hfoc]; ring
  have hd0 : HasDerivAt f 0 x₀ := by rw [← h0]; exact hderiv x₀ hx₀
  have hpos : ∀ x, 0 < x → f x ≤ f x₀ := by
    intro x hx
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · have := hconc.le_slope_of_hasDerivAt (mem_Ioi.mpr hx) (mem_Ioi.mpr hx₀) hlt hd0
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at this
      linarith
    · rw [heq]
    · have := hconc.slope_le_of_hasDerivAt (mem_Ioi.mpr hx₀) (mem_Ioi.mpr hx) hgt hd0
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at this
      linarith
  intro x hx
  rcases hx.lt_or_eq with hx' | hx'
  · exact hpos x hx'
  · subst hx'
    show f 0 ≤ f x₀
    have hf0 : f 0 = 0 := by simp [hf, sw]
    rw [hf0]
    by_contra hneg
    push Not at hneg
    set ε := -f x₀ / (2 * C) with hε
    have hεp : 0 < ε := by rw [hε]; apply div_pos (by linarith) (by positivity)
    have h1 := hpos ε hεp
    have h2 : -C * ε ≤ f ε := by
      show -C * ε ≤ V * sw a L τ ε - C * ε
      have := sw_nonneg (τ := τ) ha hL hτ hεp.le
      nlinarith
    have h3 : -C * ε = f x₀ / 2 := by rw [hε]; field_simp
    linarith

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

/-- First-order condition at an interior global maximum on `[0, ∞)`. -/
lemma foc_of_max {f : ℝ → ℝ} {x f' : ℝ} (hx : 0 < x) (hmax : ∀ y, 0 ≤ y → f y ≤ f x)
    (hf : HasDerivAt f f' x) : f' = 0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ hf
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hmax y (le_of_lt hy)



lemma winner_payoff_eq {n m : ℕ} (V C lam T kl kw x : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (Function.update (tsProfile n m kl kw) (Sum.inl i) x) =
      V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) x - C * x := by
  rw [mw_winner_dev]; rfl

lemma winner_payoff_at_eq {n m : ℕ} (V C lam T kl kw : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (tsProfile n m kl kw) =
      V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw - C * kw := by
  rw [mw_winner_at]; rfl

lemma loser_payoff_eq {n m : ℕ} (V C lam T kl kw y : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (Function.update (tsProfile n m kl kw) (Sum.inr j) y) =
      V * (y / (y + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * y := by
  rw [mw_loser_dev]; congr 3; ring

lemma loser_payoff_at_eq {n m : ℕ} (V C lam T kl kw : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (tsProfile n m kl kw) =
      V * (kl / (kl + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * kl := by
  rw [mw_loser_at]; congr 3; ring

/-- The two normalized first-order conditions. -/
def NormFOC (n m : ℕ) (V C lam T kl kw : ℝ) : Prop :=
  C = V * sw1 (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw ∧
  C = V * (((n : ℝ) * kw + ((m : ℝ) - 1) * kl) / (kl + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) ^ 2
    * Real.exp (-(lam * T * ((n : ℝ) * kw))))

lemma foc_of_tsne {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {V C lam T kl kw : ℝ}
    (hkl : 0 < kl) (hkw : 0 < kw) (h : IsTSNE n m V C lam T kl kw) :
    NormFOC n m V C lam T kl kw := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin m := ⟨0, by omega⟩
  constructor
  · have hmax : ∀ x, 0 ≤ x → V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) x - C * x ≤
        V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw - C * kw := by
      intro x hx
      have := h.2 (Sum.inl i0) x (mem_Ici.mpr hx)
      rwa [winner_payoff_eq, winner_payoff_at_eq] at this
    have ha : 0 < kw + ((n : ℝ) - 1) * kw := by nlinarith
    have hL : 0 < (m : ℝ) * kl := by positivity
    have hd := ((hasDerivAt_sw (τ := lam * T) ha hL).const_mul V).sub ((hasDerivAt_id kw).const_mul C)
    have := foc_of_max hkw hmax hd
    linarith
  · set B := (n : ℝ) * kw + ((m : ℝ) - 1) * kl with hB
    have hBp : 0 < B := by rw [hB]; nlinarith
    set E := Real.exp (-(lam * T * ((n : ℝ) * kw)))
    have hmax : ∀ y, 0 ≤ y → V * (y / (y + B) * E) - C * y ≤ V * (kl / (kl + B) * E) - C * kl := by
      intro y hy
      have := h.2 (Sum.inr j0) y (mem_Ici.mpr hy)
      rwa [loser_payoff_eq, loser_payoff_at_eq] at this
    have hne : kl + B ≠ 0 := by linarith
    have hd : HasDerivAt (fun y => V * (y / (y + B) * E) - C * y)
        (V * ((1 * (kl + B) - kl * 1) / (kl + B) ^ 2 * E) - C * 1) kl := by
      apply HasDerivAt.sub _ ((hasDerivAt_id kl).const_mul C)
      apply HasDerivAt.const_mul
      apply HasDerivAt.mul_const
      exact (hasDerivAt_id kl).div ((hasDerivAt_id kl).add_const B) hne
    have := foc_of_max hkl hmax hd
    have e : (1 * (kl + B) - kl * 1) = B := by ring
    rw [e] at this
    linarith

lemma tsne_of_foc {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {V C lam T kl kw : ℝ} (hV : 0 < V)
    (hC : 0 < C) (hτ : 0 ≤ lam * T) (hkl : 0 < kl) (hkw : 0 < kw)
    (h : NormFOC n m V C lam T kl kw) : IsTSNE n m V C lam T kl kw := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun q => ?_, fun q y hy => ?_⟩
  · rcases q with i | j
    · exact mem_Ici.mpr hkw.le
    · exact mem_Ici.mpr hkl.le
  rcases q with i | j
  · rw [winner_payoff_eq, winner_payoff_at_eq]
    have ha : 0 ≤ ((n : ℝ) - 1) * kw := by nlinarith
    have hL : 0 < (m : ℝ) * kl := by positivity
    exact winner_global hV hC ha hL hτ hkw h.1 y hy
  · rw [loser_payoff_eq, loser_payoff_at_eq]
    have hB : 0 < (n : ℝ) * kw + ((m : ℝ) - 1) * kl := by nlinarith
    exact loser_dev_le hV (Real.exp_pos _) hkl hB hy h.2

lemma normFOC_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {V C lam T kl kw : ℝ}
    (hkl : 0 < kl) (hkw : 0 < kw) :
    NormFOC n m V C lam T kl kw ↔ IsTypeSymFOC (n + m) V C lam T (n : ℝ) kl kw := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hNm : ((n + m : ℕ) : ℝ) - n = m := by push_cast; ring
  unfold NormFOC IsTypeSymFOC
  rw [hNm]
  have e1 : sw1 (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw =
      ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * kw) *
        (1 - (m : ℝ) * kl / ((n : ℝ) * kw + (m : ℝ) * kl) *
          Real.exp (-(lam * T * (n : ℝ) * kw))) +
      (1 / (n : ℝ)) * ((m : ℝ) * kl / ((n : ℝ) * kw + (m : ℝ) * kl) ^ 2 +
        lam * T * ((m : ℝ) * kl / ((n : ℝ) * kw + (m : ℝ) * kl))) *
        Real.exp (-(lam * T * (n : ℝ) * kw)) := by
    unfold sw1 phiW psiW
    have e : kw + ((n : ℝ) - 1) * kw = (n : ℝ) * kw := by ring
    rw [e, show lam * T * ((n : ℝ) * kw) = lam * T * (n : ℝ) * kw by ring]
    have : 0 < (n : ℝ) * kw := by positivity
    have : 0 < (n : ℝ) * kw + (m : ℝ) * kl := by positivity
    field_simp
    ring
  have e2 : ((n : ℝ) * kw + ((m : ℝ) - 1) * kl) / (kl + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) ^ 2 *
        Real.exp (-(lam * T * ((n : ℝ) * kw))) =
      ((n : ℝ) * kw + ((m : ℝ) - (n : ℝ) - 1 + (n : ℝ)) * kl) / ((n : ℝ) * kw + (m : ℝ) * kl) ^ 2 *
        Real.exp (-(lam * T * (n : ℝ) * kw)) := by
    rw [show lam * T * ((n : ℝ) * kw) = lam * T * (n : ℝ) * kw by ring]
    congr 2
    · ring
    · ring
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h2]; ring_nf
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h2]; ring_nf

theorem tsne_iff_typeSymFOC (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (V C lam T kl kw : ℝ)
    (hV : 0 < V) (hC : 0 < C) (hτ : 0 ≤ lam * T) (hkl : 0 < kl) (hkw : 0 < kw) :
    IsTSNE n m V C lam T kl kw ↔ IsTypeSymFOC (n + m) V C lam T (n : ℝ) kl kw := by
  rw [← normFOC_iff hn hm hkl hkw]
  exact ⟨foc_of_tsne hn hm hkl hkw, tsne_of_foc hn hm hV hC hτ hkl hkw⟩



noncomputable def bq (n m s : ℝ) : ℝ := 2 * m + n + m * s
noncomputable def Dq (n m s : ℝ) : ℝ := bq n m s ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp s)
noncomputable def pq (n m s : ℝ) : ℝ := (bq n m s - Real.sqrt (Dq n m s)) / (2 * (n + m))

section
variable {n m s : ℝ}

lemma Dq_ge (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : n ^ 2 ≤ Dq n m s := by
  unfold Dq bq
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h1 : 0 ≤ 4 * (n + m) * m * (n - 1) * (Real.exp s - 1) := by
    apply mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have h2 : (2 * m + n) ^ 2 ≤ (2 * m + n + m * s) ^ 2 := by
    have : 0 ≤ m * s := mul_nonneg hm hs
    nlinarith
  nlinarith

lemma Dq_pos (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : 0 < Dq n m s :=
  lt_of_lt_of_le (by positivity) (Dq_ge hn hm hs)

lemma sqrtDq_ge (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : n ≤ Real.sqrt (Dq n m s) := by
  calc n = Real.sqrt (n ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (Dq n m s) := Real.sqrt_le_sqrt (Dq_ge hn hm hs)

lemma pq_quad (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    (n + m) * pq n m s ^ 2 - bq n m s * pq n m s + m * n - m * (n - 1) * Real.exp s = 0 := by
  have hD := Dq_pos hn hm hs
  have hR : Real.sqrt (Dq n m s) ^ 2 =
      bq n m s ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp s) := Real.sq_sqrt hD.le
  have hN : 0 < n + m := by linarith
  unfold pq
  field_simp
  linear_combination hR

lemma pq_zero (hn : 1 ≤ n) (hm : 0 ≤ m) : pq n m 0 = m / (n + m) := by
  unfold pq Dq bq
  have : (2 * m + n + m * 0) ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp 0) = n ^ 2 := by
    simp; ring
  rw [this, Real.sqrt_sq (by linarith)]
  have hN : 0 < n + m := by linarith
  field_simp; ring

lemma pq_pos (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) (h : (n - 1) * Real.exp s < n) :
    0 < pq n m s := by
  unfold pq
  have hN : 0 < n + m := by linarith
  apply div_pos _ (by positivity)
  have hb : 0 < bq n m s := by unfold bq; positivity
  have hlt : Dq n m s < bq n m s ^ 2 := by
    unfold Dq
    have : 0 < 4 * (n + m) * m * (n - (n - 1) * Real.exp s) := by
      apply mul_pos (by positivity) (by linarith)
    linarith
  have : Real.sqrt (Dq n m s) < bq n m s := by
    rw [show bq n m s = Real.sqrt (bq n m s ^ 2) by rw [Real.sqrt_sq hb.le]]
    exact Real.sqrt_lt_sqrt (Dq_pos hn hm.le hs).le hlt
  linarith

lemma pq_lt_one (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) (h : m * s < n) : pq n m s < 1 := by
  unfold pq
  have hN : 0 < n + m := by linarith
  rw [div_lt_one (by positivity)]
  have := sqrtDq_ge hn hm hs
  unfold bq
  nlinarith

lemma pq_le_one (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : pq n m s ≤ 1 := by
  -- general: (b - 2N) < sqrt D  or b - 2N ≤ 0
  unfold pq
  have hN : 0 < n + m := by linarith
  rw [div_le_one (by positivity)]
  have hD := Dq_pos hn hm hs
  by_cases hc : bq n m s - 2 * (n + m) ≤ 0
  · have := Real.sqrt_nonneg (Dq n m s); linarith
  · push Not at hc
    have key : (bq n m s - 2 * (n + m)) ^ 2 ≤ Dq n m s := by
      unfold Dq
      have he := Real.add_one_le_exp s
      have : bq n m s ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp s) -
          (bq n m s - 2 * (n + m)) ^ 2 =
          4 * (n + m) * m * (1 + s - n + (n - 1) * Real.exp s) := by unfold bq; ring
      have h2 : 0 ≤ 1 + s - n + (n - 1) * Real.exp s := by nlinarith
      have : 0 ≤ 4 * (n + m) * m * (1 + s - n + (n - 1) * Real.exp s) := by positivity
      linarith
    have := Real.sqrt_le_sqrt key
    rw [Real.sqrt_sq hc.le] at this
    linarith

lemma hasDerivAt_pq (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    HasDerivAt (pq n m) (-m * (pq n m s + (n - 1) * Real.exp s) / Real.sqrt (Dq n m s)) s := by
  have hD := Dq_pos hn hm hs
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr hD
  have hN : 0 < n + m := by linarith
  have hb : HasDerivAt (bq n m) m s := by
    have := ((hasDerivAt_id s).const_mul m).const_add (2 * m + n)
    unfold bq; exact this.congr_deriv (by simp)
  have hDd : HasDerivAt (Dq n m)
      (2 * bq n m s ^ 1 * m - 4 * (n + m) * m * (-( (n - 1) * Real.exp s))) s := by
    have := (hb.pow 2).sub (((Real.hasDerivAt_exp s).const_mul (n - 1)).const_sub n
      |>.const_mul (4 * (n + m) * m))
    unfold Dq
    exact this.congr_deriv (by simp)
  have hsq := hDd.sqrt hD.ne'
  have := (hb.sub hsq).div_const (2 * (n + m))
  unfold pq
  refine this.congr_deriv ?_
  have hR2 : Real.sqrt (Dq n m s) ^ 2 = Dq n m s := Real.sq_sqrt hD.le
  field_simp
  ring

/-- Only one root of the quadratic lies in `(0,1)`. -/
lemma root_unique (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) {p₁ p₂ : ℝ}
    (_h1 : 0 < p₁) (h1' : p₁ < 1) (_h2 : 0 < p₂) (h2' : p₂ < 1)
    (q1 : (n + m) * p₁ ^ 2 - bq n m s * p₁ + m * n - m * (n - 1) * Real.exp s = 0)
    (q2 : (n + m) * p₂ ^ 2 - bq n m s * p₂ + m * n - m * (n - 1) * Real.exp s = 0) :
    p₁ = p₂ := by
  by_contra hne
  have hN : 0 < n + m := by linarith
  have hsum : (n + m) * (p₁ + p₂) = bq n m s := by
    have : (p₁ - p₂) * ((n + m) * (p₁ + p₂) - bq n m s) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linarith
  have hQ1 : (n + m) - bq n m s + m * n - m * (n - 1) * Real.exp s ≤ 0 := by
    unfold bq
    have he := Real.add_one_le_exp s
    have : (n + m) - (2 * m + n + m * s) + m * n - m * (n - 1) * Real.exp s =
        m * ((n - 1) * (1 - Real.exp s) - s) := by ring
    rw [this]
    apply mul_nonpos_of_nonneg_of_nonpos hm.le
    nlinarith
  have hprod : m * n - m * (n - 1) * Real.exp s = (n + m) * (p₁ * p₂) := by
    have : m * n - m * (n - 1) * Real.exp s = -( (n + m) * p₁ ^ 2) + bq n m s * p₁ := by linarith
    rw [this, ← hsum]; ring
  have : (n + m) - bq n m s + m * n - m * (n - 1) * Real.exp s =
      (n + m) * ((1 - p₁) * (1 - p₂)) := by
    rw [← hsum]; linear_combination hprod
  have hpos : 0 < (n + m) * ((1 - p₁) * (1 - p₂)) := by
    apply mul_pos hN; apply mul_pos <;> linarith
  linarith

end



/-- Reparametrization of the type-symmetric first-order system. -/
theorem typeSymFOC_iff {N : ℕ} {n m V C lam T kl kw : ℝ} (hNm : (N : ℝ) = n + m)
    (hn : 1 ≤ n) (hm : 0 < m) (hV : 0 < V) (hkl : 0 < kl) (hkw : 0 < kw) :
    IsTypeSymFOC N V C lam T n kl kw ↔
      (C / V * (n * kw + m * kl) =
          (1 - m * kl / (n * kw + m * kl) / m) * Real.exp (-(lam * T * n * kw)) ∧
        (n + m) * (m * kl / (n * kw + m * kl)) ^ 2 -
          bq n m (lam * T * n * kw) * (m * kl / (n * kw + m * kl)) + m * n -
          m * (n - 1) * Real.exp (lam * T * n * kw) = 0) := by
  have hNm' : (N : ℝ) - n = m := by rw [hNm]; ring
  unfold IsTypeSymFOC
  rw [hNm']
  set K := n * kw + m * kl with hK
  have hn0 : 0 < n := by linarith
  have hKp : 0 < K := by rw [hK]; positivity
  set s := lam * T * n * kw with hs
  set E := Real.exp (-s) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hEs : Real.exp s = 1 / E := by rw [hE, Real.exp_neg]; field_simp
  rw [hEs]
  set X := (n + m) * (m * kl / K) ^ 2 - bq n m s * (m * kl / K) + m * n - m * (n - 1) * (1 / E)
    with hX
  -- identity: winner bracket - loser bracket = - E X / (m n W)
  have hid : ((n - 1) / (n ^ 2 * kw) * (1 - m * kl / K * E) +
      1 / n * (m * kl / K ^ 2 + lam * T * (m * kl / K)) * E) -
      ((n * kw + (m - 1) * kl) / K ^ 2 * E) = - (E * X) / (m * n * (n * kw)) := by
    rw [hX]; unfold bq; rw [hs, hK]
    field_simp
    ring
  have hL_iff : C = V * ((n * kw + (m - 1) * kl) / K ^ 2 * E) ↔
      C / V * K = (1 - m * kl / K / m) * E := by
    constructor
    · intro h; rw [h]; field_simp; rw [hK]; ring
    · intro h
      have hc : C = C / V * K * (V / K) := by field_simp
      rw [hc, h]; rw [hK] at hKp ⊢; field_simp; ring
  constructor
  · rintro ⟨hW, hL⟩
    refine ⟨hL_iff.mp hL, ?_⟩
    have : V * (- (E * X) / (m * n * (n * kw))) = 0 := by
      rw [← hid, mul_sub, ← hW, ← hL]; ring
    have hne : V * E / (m * n * (n * kw)) ≠ 0 := by positivity
    have : V * E / (m * n * (n * kw)) * X = 0 := by
      rw [← neg_eq_zero, ← this]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  · rintro ⟨hA, hB⟩
    have hL := hL_iff.mpr hA
    refine ⟨?_, hL⟩
    have : (n - 1) / (n ^ 2 * kw) * (1 - m * kl / K * E) +
        1 / n * (m * kl / K ^ 2 + lam * T * (m * kl / K)) * E =
        (n * kw + (m - 1) * kl) / K ^ 2 * E := by
      have := hid; rw [hB, mul_zero, neg_zero, zero_div] at this; linarith
    rw [this]; exact hL



noncomputable def Kq (n m ρ s : ℝ) : ℝ := (1 - pq n m s / m) * Real.exp (-s) / ρ
noncomputable def τq (n m ρ s : ℝ) : ℝ :=
  ρ * s * Real.exp s / ((1 - pq n m s) * (1 - pq n m s / m))
noncomputable def uq (n m s : ℝ) : ℝ := Real.exp (-s) * (pq n m s / m) ^ 2

section
variable {n m : ℝ}

lemma pq_continuousOn (hn : 1 ≤ n) (hm : 0 ≤ m) (a : ℝ) :
    ContinuousOn (pq n m) (Icc 0 a) := fun s hs =>
  (hasDerivAt_pq hn hm hs.1).continuousAt.continuousWithinAt

/-- `pq` is strictly decreasing wherever it is positive. -/
lemma pq_strictAntiOn (hn : 1 ≤ n) (hm : 0 < m) {a : ℝ}
    (hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s) : StrictAntiOn (pq n m) (Icc 0 a) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 a) (pq_continuousOn hn hm.le a)
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_pq hn hm.le hs.1.le).deriv]
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs.1.le)
  have hp := hpos s (Ioo_subset_Icc_self hs)
  have : 0 ≤ (n - 1) * Real.exp s := mul_nonneg (by linarith) (Real.exp_pos s).le
  apply div_neg_of_neg_of_pos _ hR
  nlinarith

lemma sqrtDq_eq {s : ℝ} (hn : 1 ≤ n) (hm : 0 ≤ m) :
    Real.sqrt (Dq n m s) = bq n m s - 2 * (n + m) * pq n m s := by
  unfold pq
  have hN : 0 < n + m := by linarith
  field_simp; ring

lemma hasDerivAt_Kq {ρ s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) :
    HasDerivAt (Kq n m ρ)
      (-(Real.exp (-s) * ((m - pq n m s) * Real.sqrt (Dq n m s) -
        m * (pq n m s + (n - 1) * Real.exp s)) / (ρ * m * Real.sqrt (Dq n m s)))) s := by
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs)
  have hp := hasDerivAt_pq hn hm.le hs
  have he : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-s) * (-1)) s := by
    have := (hasDerivAt_neg s).exp; exact this
  have := (((hp.div_const m).const_sub 1).mul he).div_const ρ
  unfold Kq
  refine this.congr_deriv ?_
  by_cases hρ : ρ = 0
  · subst hρ; simp
  field_simp
  ring

lemma h_pos {s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) (hp0 : 0 ≤ pq n m s)
    (hp1 : pq n m s < m / (n + m)) :
    0 < (m - pq n m s) * Real.sqrt (Dq n m s) - m * (pq n m s + (n - 1) * Real.exp s) := by
  have hN : 0 < n + m := by linarith
  have hq := pq_quad hn hm.le hs
  rw [sqrtDq_eq hn hm.le]
  set p := pq n m s
  have e : (m - p) * (bq n m s - 2 * (n + m) * p) - m * (p + (n - 1) * Real.exp s) =
      (n + m) * (p - m / (n + m)) * (p - 2 * m) + m ^ 2 * s := by
    have : m * (n - 1) * Real.exp s = (n + m) * p ^ 2 - bq n m s * p + m * n := by linarith
    have e2 : m * (p + (n - 1) * Real.exp s) = m * p + ((n + m) * p ^ 2 - bq n m s * p + m * n) := by
      rw [← this]; ring
    rw [e2]; unfold bq; field_simp; ring
  rw [e]
  have h1 : p - m / (n + m) < 0 := by linarith
  have h2 : p - 2 * m < 0 := by
    have : m / (n + m) ≤ m := by
      rw [div_le_iff₀ hN]; nlinarith
    linarith
  have : 0 < (n + m) * (p - m / (n + m)) * (p - 2 * m) := by
    have := mul_pos_of_neg_of_neg h1 h2
    nlinarith
  have : 0 ≤ m ^ 2 * s := by positivity
  linarith

lemma Kq_strictAntiOn {ρ a : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hρ : 0 < ρ)
    (hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s) : StrictAntiOn (Kq n m ρ) (Icc 0 a) := by
  have hanti := pq_strictAntiOn hn hm hpos
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 a)
  · intro s hs; exact (hasDerivAt_Kq (ρ := ρ) hn hm hs.1).continuousAt.continuousWithinAt
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_Kq hn hm hs.1.le).deriv]
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs.1.le)
  have hp := hpos s (Ioo_subset_Icc_self hs)
  have hlt : pq n m s < m / (n + m) := by
    rw [← pq_zero hn hm.le]
    exact hanti ⟨le_rfl, (hs.1.trans hs.2).le⟩ (Ioo_subset_Icc_self hs) hs.1
  have hh := h_pos hn hm hs.1.le hp.le hlt
  have : 0 < Real.exp (-s) * ((m - pq n m s) * Real.sqrt (Dq n m s) -
        m * (pq n m s + (n - 1) * Real.exp s)) / (ρ * m * Real.sqrt (Dq n m s)) := by positivity
  linarith

lemma uq_strictAntiOn {a : ℝ} (hn : 1 ≤ n) (hm : 0 < m)
    (hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s) : StrictAntiOn (uq n m) (Icc 0 a) := by
  have hanti := pq_strictAntiOn hn hm hpos
  intro s hs t ht hst
  unfold uq
  have h1 : Real.exp (-t) < Real.exp (-s) := Real.exp_lt_exp.mpr (by linarith)
  have hps := hpos s hs
  have hpt := hpos t ht
  have h2 : pq n m t < pq n m s := hanti hs ht hst
  have h3 : (pq n m t / m) ^ 2 < (pq n m s / m) ^ 2 := by
    apply pow_lt_pow_left₀ (div_lt_div_of_pos_right h2 hm) (by positivity) (by norm_num)
  have : 0 < (pq n m t / m) ^ 2 := by positivity
  calc Real.exp (-t) * (pq n m t / m) ^ 2 < Real.exp (-s) * (pq n m t / m) ^ 2 :=
        mul_lt_mul_of_pos_right h1 this
    _ < Real.exp (-s) * (pq n m s / m) ^ 2 := mul_lt_mul_of_pos_left h3 (Real.exp_pos _)

lemma hasDerivAt_τq {ρ s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s)
    (hg : (1 - pq n m s) * (1 - pq n m s / m) ≠ 0) :
    HasDerivAt (τq n m ρ)
      (ρ * ((1 + s) * Real.exp s * ((1 - pq n m s) * (1 - pq n m s / m)) -
        s * Real.exp s * ((pq n m s + (n - 1) * Real.exp s) * (m + 1 - 2 * pq n m s) /
          Real.sqrt (Dq n m s))) / ((1 - pq n m s) * (1 - pq n m s / m)) ^ 2) s := by
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs)
  have hp := hasDerivAt_pq hn hm.le hs
  have hg' := (hp.const_sub 1).mul ((hp.div_const m).const_sub 1)
  have hnum := ((hasDerivAt_id s).const_mul ρ).mul (Real.hasDerivAt_exp s)
  have := hnum.div hg' hg
  unfold τq
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  field_simp
  ring

lemma τq_strictMonoOn {ρ a : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hρ : 0 < ρ)
    (hdom : ∀ s ∈ Icc 0 a, 0 < pq n m s ∧ pq n m s ≤ m / (n + m) ∧ Real.exp s ≤ 2)
    (hsmall : 2 * (m + 1) * a < (n / (n + m)) * (1 - 1 / (n + m))) :
    StrictMonoOn (τq n m ρ) (Icc 0 a) := by
  have hm0 : 0 < m := by linarith
  have hN : 0 < n + m := by linarith
  have hgpos : ∀ s ∈ Icc 0 a, 0 < 1 - pq n m s ∧ 0 < 1 - pq n m s / m := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hdom s hs
    have h3 : m / (n + m) < 1 := by rw [div_lt_one hN]; linarith
    have h4 : pq n m s / m ≤ 1 / (n + m) := by
      rw [div_le_iff₀ hm0]; calc pq n m s ≤ m / (n + m) := h2
        _ = 1 / (n + m) * m := by ring
    have h5 : 1 / (n + m) < 1 := by rw [div_lt_one hN]; linarith
    constructor <;> linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 a)
  · intro s hs
    obtain ⟨h1, h2⟩ := hgpos s hs
    exact (hasDerivAt_τq (ρ := ρ) hn hm0 hs.1 (by positivity)).continuousAt.continuousWithinAt
  intro s hs
  rw [interior_Icc] at hs
  have hsI := Ioo_subset_Icc_self hs
  obtain ⟨hg1, hg2⟩ := hgpos s hsI
  rw [(hasDerivAt_τq hn hm0 hs.1.le (by positivity)).deriv]
  obtain ⟨hp0, hpm, he2⟩ := hdom s hsI
  have hR : n ≤ Real.sqrt (Dq n m s) := sqrtDq_ge hn hm0.le hs.1.le
  have hRp : 0 < Real.sqrt (Dq n m s) := lt_of_lt_of_le (by linarith) hR
  have hp1 : pq n m s ≤ 1 := pq_le_one hn hm0.le hs.1.le
  set p := pq n m s
  set g := (1 - p) * (1 - p / m)
  have hg0 : (n / (n + m)) * (1 - 1 / (n + m)) ≤ g := by
    have a1 : n / (n + m) ≤ 1 - p := by
      have : n / (n + m) = 1 - m / (n + m) := by field_simp; ring
      linarith
    have a2 : 1 - 1 / (n + m) ≤ 1 - p / m := by
      have : p / m ≤ 1 / (n + m) := by
        rw [div_le_iff₀ hm0]; calc p ≤ m / (n + m) := hpm
          _ = 1 / (n + m) * m := by ring
      linarith
    apply mul_le_mul a1 a2 _ (by linarith)
    have : 1 / (n + m) ≤ 1 := by rw [div_le_one hN]; linarith
    linarith
  -- bound on g'
  have hgd : (p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) / Real.sqrt (Dq n m s) ≤ 2 * (m + 1) := by
    rw [div_le_iff₀ hRp]
    have b1 : p + (n - 1) * Real.exp s ≤ 2 * n := by nlinarith
    have b2 : m + 1 - 2 * p ≤ m + 1 := by linarith
    have b3 : 0 ≤ m + 1 - 2 * p := by linarith
    have b4 : 0 ≤ p + (n - 1) * Real.exp s := by
      have := Real.exp_pos s; nlinarith
    calc (p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) ≤ (2 * n) * (m + 1) :=
          mul_le_mul b1 b2 b3 (by linarith)
      _ ≤ 2 * (m + 1) * Real.sqrt (Dq n m s) := by nlinarith
  apply div_pos _ (by positivity)
  apply mul_pos hρ
  have hes : 0 < Real.exp s := Real.exp_pos s
  have key : s * ((p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) / Real.sqrt (Dq n m s)) <
      (1 + s) * g := by
    have : s * ((p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) / Real.sqrt (Dq n m s)) ≤
        s * (2 * (m + 1)) := mul_le_mul_of_nonneg_left hgd hs.1.le
    have : s * (2 * (m + 1)) ≤ a * (2 * (m + 1)) :=
      mul_le_mul_of_nonneg_right hs.2.le (by linarith)
    have : (n / (n + m)) * (1 - 1 / (n + m)) ≤ (1 + s) * g := by
      have : 0 ≤ s * g := mul_nonneg hs.1.le (by positivity)
      nlinarith
    nlinarith
  have := mul_lt_mul_of_pos_left key hes
  nlinarith

end



lemma domain_exists {n m : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ a : ℝ, 0 < a ∧ 2 * (m + 1) * a < (n / (n + m)) * (1 - 1 / (n + m)) ∧
      ∀ s ∈ Icc 0 a, (n - 1) * Real.exp s < n ∧ m * s < n ∧ Real.exp s ≤ 2 := by
  have hN : 0 < n + m := by linarith
  set g₀ := (n / (n + m)) * (1 - 1 / (n + m)) with hg₀
  have hg₀p : 0 < g₀ := by
    have : 1 / (n + m) < 1 := by rw [div_lt_one hN]; linarith
    have : 0 < 1 - 1 / (n + m) := by linarith
    positivity
  set a := min (1 / 2) (min (1 / (4 * n)) (min (n / (2 * m)) (g₀ / (4 * (m + 1))))) with ha
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hap : 0 < a := by
    apply lt_min (by norm_num); apply lt_min (by positivity)
    apply lt_min (by positivity) (by positivity)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have ha2 : a ≤ 1 / (4 * n) := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ n / (2 * m) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : a ≤ g₀ / (4 * (m + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, hap, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at ha4
    nlinarith
  intro s hs
  have hs1 : s ≤ 1 / 2 := hs.2.trans ha1
  have hexp : Real.exp s ≤ 1 / (1 - s) := Real.exp_bound_div_one_sub_of_interval hs.1 (by linarith)
  have h1s : 0 < 1 - s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hns : n * s ≤ 1 / 4 := by
      have := hs.2.trans ha2
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have : (n - 1) * Real.exp s ≤ (n - 1) * (1 / (1 - s)) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    have : (n - 1) * (1 / (1 - s)) < n := by
      rw [mul_one_div, div_lt_iff₀ h1s]; nlinarith
    linarith
  · have := hs.2.trans ha3
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  · calc Real.exp s ≤ 1 / (1 - s) := hexp
      _ ≤ 2 := by rw [div_le_iff₀ h1s]; linarith



section
variable {n m ρ : ℝ}

lemma param_identities {s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hρ : 0 < ρ)
    (hp1 : pq n m s < 1) (hpm : pq n m s < m) :
    let p := pq n m s
    let K := Kq n m ρ s
    n * ((1 - p) * K / n) + m * (p * K / m) = K ∧
    τq n m ρ s * (n * ((1 - p) * K / n)) = s ∧
    ρ * K = (1 - p / m) * Real.exp (-s) := by
  intro p K
  have hn0 : 0 < n := by linarith
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - p / m := by
    have : p / m < 1 := by rw [div_lt_one hm]; exact hpm
    linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · simp only [K, p, Kq, τq]
    have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    have hmp : 0 < m - pq n m s := by linarith
    rw [div_eq_iff (ne_of_gt (mul_pos h1 hmp))]
    linear_combination (s * (1 - pq n m s) * (m - pq n m s)) * he
  · simp only [K, p, Kq]; field_simp

end

theorem main51 (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (hN : 3 ≤ nw + nl)
    (V C lam : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam) :
    ∃ Tbar : ℝ, 0 < Tbar ∧ ∃ kl kw : ℝ → ℝ,
      (∀ T ∈ Set.Ico 0 Tbar,
        0 < kl T ∧ 0 < kw T ∧ IsTSNE nw nl V C lam T (kl T) (kw T) ∧
        ∀ a b : ℝ, 0 < a → 0 < b → IsTSNE nw nl V C lam T a b → a = kl T ∧ b = kw T) ∧
      StrictAntiOn (fun T => (nw : ℝ) * kw T + (nl : ℝ) * kl T) (Set.Ico 0 Tbar) ∧
      StrictMonoOn
        (fun T => V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T (kl T) (kw T))
        (Set.Ico 0 Tbar) := by
  set n : ℝ := (nw : ℝ) with hn_def
  set m : ℝ := (nl : ℝ) with hm_def
  have hn : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hnw
  have hm : (1 : ℝ) ≤ m := by rw [hm_def]; exact_mod_cast hnl
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hNm : ((nw + nl : ℕ) : ℝ) = n + m := by rw [hn_def, hm_def]; push_cast; ring
  set ρ := C / V with hρ
  have hρp : 0 < ρ := div_pos hC hV
  obtain ⟨a, ha, hsmall, hdom⟩ := domain_exists hn hm
  have hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s := fun s hs => pq_pos hn hm0 hs.1 (hdom s hs).1
  have hanti := pq_strictAntiOn hn hm0 hpos
  have hple : ∀ s ∈ Icc 0 a, pq n m s ≤ m / (n + m) := by
    intro s hs
    rw [← pq_zero hn hm0.le]
    exact hanti.antitoneOn ⟨le_rfl, ha.le⟩ hs hs.1
  have hplt1 : ∀ s ∈ Icc 0 a, pq n m s < 1 := fun s hs =>
    pq_lt_one hn hm0.le hs.1 (hdom s hs).2.1
  have hpltm : ∀ s ∈ Icc 0 a, pq n m s < m := fun s hs => lt_of_lt_of_le (hplt1 s hs) hm
  have hτmono := τq_strictMonoOn (ρ := ρ) hn hm hρp
    (fun s hs => ⟨hpos s hs, hple s hs, (hdom s hs).2.2⟩) hsmall
  have hKanti := Kq_strictAntiOn (ρ := ρ) hn hm0 hρp hpos
  have huanti := uq_strictAntiOn hn hm0 hpos
  have hg : ∀ s ∈ Icc 0 a, 0 < 1 - pq n m s ∧ 0 < 1 - pq n m s / m := by
    intro s hs
    have h1 := hplt1 s hs
    have : pq n m s / m < 1 := by rw [div_lt_one hm0]; exact hpltm s hs
    constructor <;> linarith
  have hτcont : ContinuousOn (τq n m ρ) (Icc 0 a) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hg s hs
    exact (hasDerivAt_τq (ρ := ρ) hn hm0 hs.1 (by positivity)).continuousAt.continuousWithinAt
  have hτ0 : τq n m ρ 0 = 0 := by simp [τq]
  have hτa : 0 < τq n m ρ a := by
    rw [← hτ0]; exact hτmono ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
  set Tbar := min (τq n m ρ a) (ρ * a) / lam with hTbar
  have hTbarp : 0 < Tbar := div_pos (lt_min hτa (by positivity)) hlam
  have hlamT : ∀ T ∈ Ico 0 Tbar, 0 ≤ lam * T ∧ lam * T < τq n m ρ a ∧ lam * T < ρ * a := by
    intro T hT
    have h1 : lam * T < min (τq n m ρ a) (ρ * a) := by
      have := hT.2; rw [hTbar, lt_div_iff₀ hlam] at this; linarith
    exact ⟨mul_nonneg hlam.le hT.1, lt_of_lt_of_le h1 (min_le_left _ _),
      lt_of_lt_of_le h1 (min_le_right _ _)⟩
  have hex : ∀ T ∈ Ico 0 Tbar, ∃ s ∈ Icc 0 a, τq n m ρ s = lam * T := by
    intro T hT
    obtain ⟨h0, h1, -⟩ := hlamT T hT
    have := intermediate_value_Icc ha.le hτcont (show lam * T ∈ Icc (τq n m ρ 0) (τq n m ρ a)
      from ⟨by rw [hτ0]; exact h0, h1.le⟩)
    obtain ⟨s, hs, hs'⟩ := this
    exact ⟨s, hs, hs'⟩
  classical
  let σ : ℝ → ℝ := fun T =>
    if h : (∃ s ∈ Icc 0 a, τq n m ρ s = lam * T) then h.choose else 0
  have hσ : ∀ T ∈ Ico 0 Tbar, σ T ∈ Icc 0 a ∧ τq n m ρ (σ T) = lam * T := by
    intro T hT
    have h := hex T hT
    simp only [σ, dif_pos h]
    exact h.choose_spec
  have hσmono : StrictMonoOn σ (Ico 0 Tbar) := by
    intro T₁ h₁ T₂ h₂ h12
    obtain ⟨hs1, ht1⟩ := hσ T₁ h₁
    obtain ⟨hs2, ht2⟩ := hσ T₂ h₂
    by_contra hcon
    push Not at hcon
    have := hτmono.monotoneOn hs2 hs1 hcon
    rw [ht1, ht2] at this
    have := mul_lt_mul_of_pos_left h12 hlam
    linarith
  let klf : ℝ → ℝ := fun T => pq n m (σ T) * Kq n m ρ (σ T) / m
  let kwf : ℝ → ℝ := fun T => (1 - pq n m (σ T)) * Kq n m ρ (σ T) / n
  have hKpos : ∀ s ∈ Icc 0 a, 0 < Kq n m ρ s := by
    intro s hs
    obtain ⟨-, h2⟩ := hg s hs
    unfold Kq; positivity
  -- the FOC at the parametrized point
  have hfoc : ∀ T ∈ Ico 0 Tbar, IsTypeSymFOC (nw + nl) V C lam T n (klf T) (kwf T) := by
    intro T hT
    obtain ⟨hs, hτs⟩ := hσ T hT
    obtain ⟨e1, e2, e3⟩ := param_identities (ρ := ρ) (s := σ T) hn hm0 hρp (hplt1 _ hs)
      (hpltm _ hs)
    obtain ⟨hg1, hg2⟩ := hg _ hs
    have hK := hKpos _ hs
    have hp := hpos _ hs
    rw [typeSymFOC_iff hNm hn hm0 hV (by positivity) (by positivity)]
    simp only [klf, kwf]
    rw [e1]
    have hs' : lam * T * n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n) = σ T := by
      calc lam * T * n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n)
          = τq n m ρ (σ T) * (n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n)) := by
            rw [hτs]; ring
        _ = σ T := e2
    rw [hs']
    have hp' : m * (pq n m (σ T) * Kq n m ρ (σ T) / m) / Kq n m ρ (σ T) = pq n m (σ T) := by
      field_simp
    rw [hp']
    refine ⟨?_, pq_quad hn hm0.le hs.1⟩
    rw [← hρ, e3]
  refine ⟨Tbar, hTbarp, klf, kwf, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨hs, hτs⟩ := hσ T hT
    obtain ⟨hg1, hg2⟩ := hg _ hs
    have hK := hKpos _ hs
    have hp := hpos _ hs
    have hklp : 0 < klf T := by simp only [klf]; positivity
    have hkwp : 0 < kwf T := by simp only [kwf]; positivity
    obtain ⟨h0, -, hρa⟩ := hlamT T hT
    refine ⟨hklp, hkwp, ?_, ?_⟩
    · exact (tsne_iff_typeSymFOC nw nl hnw hnl V C lam T _ _ hV hC h0 hklp hkwp).mpr (hfoc T hT)
    intro x y hx hy hxy
    have hF := (tsne_iff_typeSymFOC nw nl hnw hnl V C lam T x y hV hC h0 hx hy).mp hxy
    rw [typeSymFOC_iff hNm hn hm0 hV hx hy] at hF
    obtain ⟨hA, hB⟩ := hF
    set K' := n * y + m * x with hK'
    have hK'p : 0 < K' := by positivity
    set p' := m * x / K' with hp'
    set s' := lam * T * n * y with hs'
    have hp'0 : 0 < p' := by positivity
    have hp'1 : p' < 1 := by
      rw [hp', div_lt_one hK'p, hK']; nlinarith
    have hp'm : p' / m < 1 := by
      rw [div_lt_one hm0]; linarith
    have hs'0 : 0 ≤ s' := by rw [hs']; have := mul_nonneg h0 hn0.le; positivity
    -- s' ≤ lam T / ρ < a
    have hW : ρ * (n * y) = (1 - p') * (1 - p' / m) * Real.exp (-s') := by
      have : n * y = (1 - p') * K' := by rw [hp', hK']; field_simp; ring
      have hρK : ρ * K' = (1 - p' / m) * Real.exp (-s') := by rw [hρ]; exact hA
      calc ρ * (n * y) = (1 - p') * (ρ * K') := by rw [this]; ring
        _ = _ := by rw [hρK]; ring
    have hWle : ρ * (n * y) ≤ 1 := by
      rw [hW]
      have h1 : (1 - p') * (1 - p' / m) ≤ 1 := by
        have : 0 ≤ p' / m := by positivity
        exact mul_le_one₀ (by linarith) (by linarith) (by linarith)
      have h2 : Real.exp (-s') ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      have h3 : 0 ≤ (1 - p') * (1 - p' / m) := by
        apply mul_nonneg <;> linarith
      calc (1 - p') * (1 - p' / m) * Real.exp (-s') ≤ 1 * 1 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
        _ = 1 := by ring
    have hs'a : s' < a := by
      have : s' * ρ ≤ lam * T := by
        rw [hs']
        have : lam * T * n * y * ρ = lam * T * (ρ * (n * y)) := by ring
        rw [this]
        calc lam * T * (ρ * (n * y)) ≤ lam * T * 1 := mul_le_mul_of_nonneg_left hWle h0
          _ = lam * T := by ring
      by_contra hcon
      push Not at hcon
      have : ρ * a ≤ s' * ρ := by rw [mul_comm s']; exact mul_le_mul_of_nonneg_left hcon hρp.le
      linarith
    have hs'I : s' ∈ Icc 0 a := ⟨hs'0, hs'a.le⟩
    -- p' is the root pq
    have hpeq : p' = pq n m s' :=
      root_unique hn hm0 hs'0 hp'0 hp'1 (hpos _ hs'I) (hplt1 _ hs'I) hB (pq_quad hn hm0.le hs'0)
    -- K' = Kq s'
    have hKeq : K' = Kq n m ρ s' := by
      unfold Kq; rw [← hpeq]
      have : C / V * K' = ρ * K' := by rw [hρ]
      rw [this] at hA
      rw [eq_div_iff hρp.ne']; linarith
    -- τq s' = lam T
    have hτeq : τq n m ρ s' = lam * T := by
      obtain ⟨-, e2, -⟩ := param_identities (ρ := ρ) (s := s') hn hm0 hρp (hplt1 _ hs'I)
        (hpltm _ hs'I)
      have hy' : n * ((1 - pq n m s') * Kq n m ρ s' / n) = n * y := by
        rw [← hpeq, ← hKeq, hp', hK']; field_simp; ring
      rw [hy'] at e2
      have hny : 0 < n * y := by positivity
      have : (τq n m ρ s' - lam * T) * (n * y) = 0 := by
        have : lam * T * (n * y) = s' := by rw [hs']; ring
        linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hσeq : s' = σ T := hτmono.injOn hs'I hs (by rw [hτeq, hτs])
    constructor
    · simp only [klf]; rw [← hσeq, ← hpeq, ← hKeq, hp']; field_simp
    · simp only [kwf]; rw [← hσeq, ← hpeq, ← hKeq, hp', hK']; field_simp; ring
  · -- total effort
    have heq : ∀ T ∈ Ico 0 Tbar, n * kwf T + m * klf T = Kq n m ρ (σ T) := by
      intro T hT
      obtain ⟨hs, -⟩ := hσ T hT
      exact (param_identities (ρ := ρ) (s := σ T) hn hm0 hρp (hplt1 _ hs) (hpltm _ hs)).1
    intro T₁ h₁ T₂ h₂ h12
    show n * kwf T₂ + m * klf T₂ < n * kwf T₁ + m * klf T₁
    rw [heq T₁ h₁, heq T₂ h₂]
    exact hKanti (hσ T₁ h₁).1 (hσ T₂ h₂).1 (hσmono h₁ h₂ h12)
  · -- revenue
    have heq : ∀ T ∈ Ico 0 Tbar,
        mwLoserValue nw nl V C lam T (klf T) (kwf T) = V * uq n m (σ T) := by
      intro T hT
      obtain ⟨hs, hτs⟩ := hσ T hT
      obtain ⟨e1, e2, e3⟩ := param_identities (ρ := ρ) (s := σ T) hn hm0 hρp (hplt1 _ hs)
        (hpltm _ hs)
      obtain ⟨hg1, hg2⟩ := hg _ hs
      have hK := hKpos _ hs
      unfold mwLoserValue
      rw [← hn_def, ← hm_def, e1]
      have hs' : lam * T * (n * kwf T) = σ T := by
        calc lam * T * (n * kwf T)
            = τq n m ρ (σ T) * (n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n)) := by
              rw [hτs]
          _ = σ T := e2
      rw [hs']
      have hC' : C = V * ρ := by rw [hρ]; field_simp
      rw [hC']
      unfold uq
      simp only [klf]
      have : ρ * Kq n m ρ (σ T) = (1 - pq n m (σ T) / m) * Real.exp (-σ T) := e3
      field_simp
      rw [mul_comm (Kq n m ρ (σ T)) ρ, this]
      field_simp; ring
    intro T₁ h₁ T₂ h₂ h12
    show V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T₁ (klf T₁) (kwf T₁) <
      V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T₂ (klf T₂) (kwf T₂)
    rw [heq T₁ h₁, heq T₂ h₂, hNm]
    have := huanti (hσ T₁ h₁).1 (hσ T₂ h₂).1 (hσmono h₁ h₂ h12)
    have hNp : 0 < n + m := by linarith
    have := mul_lt_mul_of_pos_left this hV
    nlinarith

end TimePriorityAuction.AuxMW

open TimePriorityAuction in
theorem solution (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (hN : 3 ≤ nw + nl)
    (V C lam : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam) :
    ∃ Tbar : ℝ, 0 < Tbar ∧ ∃ kl kw : ℝ → ℝ,
      (∀ T ∈ Set.Ico 0 Tbar,
        0 < kl T ∧ 0 < kw T ∧ IsTSNE nw nl V C lam T (kl T) (kw T) ∧
        ∀ a b : ℝ, 0 < a → 0 < b → IsTSNE nw nl V C lam T a b → a = kl T ∧ b = kw T) ∧
      StrictAntiOn (fun T => (nw : ℝ) * kw T + (nl : ℝ) * kl T) (Set.Ico 0 Tbar) ∧
      StrictMonoOn
        (fun T => V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T (kl T) (kw T))
        (Set.Ico 0 Tbar) :=
  TimePriorityAuction.AuxMW.main51 nw nl hnw hnl hN V C lam hV hC hlam
