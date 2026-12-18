-- Prove2me | solution 1 for AdessoEoF.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:34:20.585278+00:00
-- url     : https://prove2.me/submissions/b3ae5064-d9a7-4b3f-8716-1f1f4d5177aa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Theorems.hex_a2.hex_b7.Thm_AdessoEoF_theorem_S4

open scoped ENNReal ComplexConjugate

open AdessoEoF

namespace WT2

/-! ## Scalars -/

lemma calE_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    calE q = -Real.log (1 - q ^ 2) - 2 * q ^ 2 * Real.log q / (1 - q ^ 2) := by
  have h1 : 0 < 1 - q ^ 2 := by nlinarith
  have hy : 0 < q ^ 2 / (1 - q ^ 2) := by positivity
  have hy1 : q ^ 2 / (1 - q ^ 2) + 1 = 1 / (1 - q ^ 2) := by field_simp; ring
  unfold calE gFun Real.negMulLog
  rw [hy1, Real.log_div (by positivity) h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_one,
    Real.log_pow]
  field_simp
  ring

lemma lam_pos (q t : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1) : 0 < lam q t := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have hl : Real.log q < 0 := Real.log_neg hq0 hq1
  have h1 : 0 < t - q := by linarith
  have h2 : 0 < 1 - t * q := by nlinarith
  unfold lam
  apply div_pos
  · nlinarith
  · positivity

lemma key_identity (q t : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    -Real.log (1 - q ^ 2) - lam q t * t * q + lam q t = calE q + lam q t * dt t q := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have h1 : 0 < 1 - q ^ 2 := by nlinarith
  have h2 : 0 < t - q := by linarith
  have h3 : 0 < 1 - t * q := by nlinarith
  have h3' : 1 - q * t ≠ 0 := by intro h; nlinarith
  rw [calE_eq q hq0 hq1]
  unfold lam dt
  field_simp
  ring

/-- Uniqueness of the positive root of `κ cosh w − w = c` when `κ ≤ c`. -/
lemma root_lt (κ c w1 w2 : ℝ) (hκ : 0 < κ) (h0 : κ ≤ c) (hw1 : 0 < w1) (h12 : w1 < w2)
    (hr2 : κ * Real.cosh w2 - w2 = c) : κ * Real.cosh w1 - w1 < c := by
  have hw2 : 0 < w2 := lt_trans hw1 h12
  set a := (w2 - w1) / w2 with ha
  set b := w1 / w2 with hb
  have ha0 : 0 < a := div_pos (by linarith) hw2
  have hb0 : 0 < b := div_pos hw1 hw2
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hw1e : w1 = a * 0 + b * w2 := by rw [hb]; field_simp; ring
  have hw1b : w1 = b * w2 := by rw [hw1e]; ring
  have e1 : Real.exp w1 < a * Real.exp 0 + b * Real.exp w2 := by
    have := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ w2) (ne_of_lt hw2) ha0 hb0 hab
    rw [hw1b]
    simpa [smul_eq_mul] using this
  have e2 : Real.exp (-w1) ≤ a * Real.exp 0 + b * Real.exp (-w2) := by
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-w2)) ha0.le hb0.le hab
    have hh : a • (0 : ℝ) + b • (-w2) = -w1 := by rw [hw1e]; simp [smul_eq_mul]
    rw [hh] at this
    simpa [smul_eq_mul] using this
  have hc : Real.cosh w1 < a * 1 + b * Real.cosh w2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    rw [Real.exp_zero] at e1 e2
    linarith
  have : κ * Real.cosh w1 < κ * (a * 1 + b * Real.cosh w2) := mul_lt_mul_of_pos_left hc hκ
  have hc2 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  have hw1' : w1 = b * w2 := by rw [hw1e]; ring
  nlinarith [mul_le_mul_of_nonneg_left h0 ha0.le]

lemma calibW_eq (α β κ w0 : ℝ) (hκ : 0 < κ) (hw0 : 0 < w0)
    (hroot : κ * Real.cosh w0 - w0 = (α + β) / 2) (h0 : κ ≤ (α + β) / 2) :
    calibW α β κ = w0 := by
  have hex : ∃ w : ℝ, 0 < w ∧ κ * Real.cosh w - w = (α + β) / 2 := ⟨w0, hw0, hroot⟩
  unfold calibW
  rw [dif_pos hex]
  obtain ⟨hw, hwr⟩ := hex.choose_spec
  rcases lt_trichotomy hex.choose w0 with h | h | h
  · exact absurd hwr (ne_of_lt (root_lt κ _ _ _ hκ h0 hw h hroot))
  · exact h
  · exact absurd hroot (ne_of_lt (root_lt κ _ _ _ hκ h0 hw0 h hwr))

/-- The calibration for `κ = λ t`, `α + β = λ (t² + 1)`. -/
lemma calib_lam (q t α β : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1)
    (hab : α + β = lam q t * (t ^ 2 + 1)) :
    calibW α β (lam q t * t) = -Real.log q := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have hl := lam_pos q t hq0 hqt ht
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have h2 : 0 < t - q := by linarith
  have h3 : 0 < 1 - t * q := by nlinarith
  have h3' : 1 - t * q ≠ 0 := h3.ne'
  have h2' : t - q ≠ 0 := h2.ne'
  have h3'' : 1 - q * t ≠ 0 := by intro h; nlinarith
  have hL : lam q t * ((t - q) * (1 - t * q)) = -2 * q * Real.log q := by
    unfold lam; field_simp
  apply calibW_eq α β _ _ (mul_pos hl (by linarith)) (by linarith)
  · rw [hab, Real.cosh_eq, neg_neg, Real.exp_log hq0, Real.exp_neg, Real.exp_log hq0]
    have key : lam q t * t * ((q + q⁻¹) / 2) - lam q t * (t ^ 2 + 1) / 2 =
        lam q t * ((t - q) * (1 - t * q)) / (2 * q) := by
      field_simp; ring
    rw [hL] at key
    have k2 : -2 * q * Real.log q / (2 * q) = -Real.log q := by field_simp
    linarith
  · rw [hab]
    nlinarith [sq_nonneg (1 - t)]

/-! ## Fock-space identities -/

section Fock

variable {m : ℕ}

/-- `x ↦ x + e_j` on Alice's side. -/
def shA (j : Fin m) (x : BiIdx (Fin m) (Fin m)) : BiIdx (Fin m) (Fin m) :=
  (Function.update x.1 j (x.1 j + 1), x.2)

/-- `x ↦ x + e_j` on Bob's side. -/
def shB (j : Fin m) (x : BiIdx (Fin m) (Fin m)) : BiIdx (Fin m) (Fin m) :=
  (x.1, Function.update x.2 j (x.2 j + 1))

lemma shA_inj (j : Fin m) : Function.Injective (shA j) := by
  intro x y h
  simp only [shA, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hj : x.1 j = y.1 j := by
    have := congrFun h1 j
    simp only [Function.update_self] at this
    omega
  refine Prod.ext (funext fun r => ?_) h2
  by_cases hr : r = j
  · subst hr; exact hj
  · have := congrFun h1 r
    simpa [Function.update_of_ne hr] using this

lemma shB_inj (j : Fin m) : Function.Injective (shB j) := by
  intro x y h
  simp only [shB, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hj : x.2 j = y.2 j := by
    have := congrFun h2 j
    simp only [Function.update_self] at this
    omega
  refine Prod.ext h1 (funext fun r => ?_)
  by_cases hr : r = j
  · subst hr; exact hj
  · have := congrFun h2 r
    simpa [Function.update_of_ne hr] using this

lemma shA_range (j : Fin m) (y : BiIdx (Fin m) (Fin m)) (hy : y.1 j ≠ 0) :
    y ∈ Set.range (shA j) := by
  refine ⟨(Function.update y.1 j (y.1 j - 1), y.2), ?_⟩
  simp only [shA, Function.update_self, Function.update_idem]
  refine Prod.ext ?_ rfl
  simp only
  rw [show y.1 j - 1 + 1 = y.1 j by omega, Function.update_eq_self]

lemma shB_range (j : Fin m) (y : BiIdx (Fin m) (Fin m)) (hy : y.2 j ≠ 0) :
    y ∈ Set.range (shB j) := by
  refine ⟨(y.1, Function.update y.2 j (y.2 j - 1)), ?_⟩
  simp only [shB, Function.update_self, Function.update_idem]
  refine Prod.ext rfl ?_
  simp only
  rw [show y.2 j - 1 + 1 = y.2 j by omega, Function.update_eq_self]

lemma sh_comm (j : Fin m) (y : BiIdx (Fin m) (Fin m)) : shB j (shA j y) = shA j (shB j y) := rfl

variable (ψ : BiIdx (Fin m) (Fin m) → ℂ)

lemma aA_apply (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    aA j ψ x = (Real.sqrt ((x.1 j : ℝ) + 1) : ℂ) * ψ (shA j x) := rfl

lemma bB_apply (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    bB j ψ x = (Real.sqrt ((x.2 j : ℝ) + 1) : ℂ) * ψ (shB j x) := rfl

lemma aAdag_zero (j : Fin m) (x : BiIdx (Fin m) (Fin m)) (hx : x.1 j = 0) : aAdag j ψ x = 0 := by
  simp [aAdag, raiseM, hx]

lemma bBdag_zero (j : Fin m) (x : BiIdx (Fin m) (Fin m)) (hx : x.2 j = 0) : bBdag j ψ x = 0 := by
  simp [bBdag, raiseM, hx]

lemma aAdag_shA (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    aAdag j ψ (shA j y) = (Real.sqrt ((y.1 j : ℝ) + 1) : ℂ) * ψ y := by
  simp only [aAdag, raiseM, shA, Function.update_self, Function.update_idem,
    Nat.add_sub_cancel, Function.update_eq_self, Nat.add_one_ne_zero, if_false]
  push_cast
  rfl

lemma bBdag_shB (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    bBdag j ψ (shB j y) = (Real.sqrt ((y.2 j : ℝ) + 1) : ℂ) * ψ y := by
  simp only [bBdag, raiseM, shB, Function.update_self, Function.update_idem,
    Nat.add_sub_cancel, Function.update_eq_self, Nat.add_one_ne_zero, if_false]
  push_cast
  rfl

lemma norm_sqrt_mul_sq (a : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    ‖(Real.sqrt a : ℂ) * z‖ ^ 2 = a * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_pow,
    Real.sq_sqrt ha]

end Fock

section Sums

variable {m : ℕ} (ψ : BiIdx (Fin m) (Fin m) → ℂ)

/-- `⟨N_{A_j}⟩`. -/
noncomputable def NA (j : Fin m) : ℝ := ∑' x, (x.1 j : ℝ) * ‖ψ x‖ ^ 2

/-- `⟨N_{B_j}⟩`. -/
noncomputable def NB (j : Fin m) : ℝ := ∑' x, (x.2 j : ℝ) * ‖ψ x‖ ^ 2

/-- `⟨ψ, a_j b_j ψ⟩`. -/
noncomputable def Sab (j : Fin m) : ℂ := ∑' y, conj (ψ y) * aA j (bB j ψ) y

lemma summ_N (hE : energyVec ψ < ⊤) : Summable (fun x => (totalN x : ℝ) * ‖ψ x‖ ^ 2) := by
  have h := ENNReal.summable_toReal hE.ne
  refine h.congr fun x => ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma summ_A1 (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x : BiIdx (Fin m) (Fin m) => (x.1 j : ℝ) * ‖ψ x‖ ^ 2) := by
  refine (summ_N ψ hE).of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
  gcongr
  have : x.1 j ≤ totalN x := by
    unfold totalN
    exact le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (x.1 i)) (Finset.mem_univ j))
      (Nat.le_add_right _ _)
  exact_mod_cast this

lemma summ_B1 (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x : BiIdx (Fin m) (Fin m) => (x.2 j : ℝ) * ‖ψ x‖ ^ 2) := by
  refine (summ_N ψ hE).of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
  gcongr
  have : x.2 j ≤ totalN x := by
    unfold totalN
    exact le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (x.2 i)) (Finset.mem_univ j))
      (Nat.le_add_left _ _)
  exact_mod_cast this

lemma aA_sq (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    ‖aA j ψ x‖ ^ 2 = ((shA j x).1 j : ℝ) * ‖ψ (shA j x)‖ ^ 2 := by
  rw [aA_apply, norm_sqrt_mul_sq _ (by positivity)]
  simp [shA]

lemma bB_sq (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    ‖bB j ψ x‖ ^ 2 = ((shB j x).2 j : ℝ) * ‖ψ (shB j x)‖ ^ 2 := by
  rw [bB_apply, norm_sqrt_mul_sq _ (by positivity)]
  simp [shB]

lemma summ_aA (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x => ‖aA j ψ x‖ ^ 2) := by
  have := (summ_A1 ψ hE j).comp_injective (shA_inj j)
  refine this.congr fun x => ?_
  rw [aA_sq]; rfl

lemma summ_bB (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x => ‖bB j ψ x‖ ^ 2) := by
  have := (summ_B1 ψ hE j).comp_injective (shB_inj j)
  refine this.congr fun x => ?_
  rw [bB_sq]; rfl

lemma tsum_aA (j : Fin m) : ∑' x, ‖aA j ψ x‖ ^ 2 = NA ψ j := by
  simp_rw [aA_sq]
  unfold NA
  apply (shA_inj j).tsum_eq (f := fun y : BiIdx (Fin m) (Fin m) => (y.1 j : ℝ) * ‖ψ y‖ ^ 2)
  intro y hy
  apply shA_range
  intro h0
  apply hy
  simp [h0]

lemma tsum_bB (j : Fin m) : ∑' x, ‖bB j ψ x‖ ^ 2 = NB ψ j := by
  simp_rw [bB_sq]
  unfold NB
  apply (shB_inj j).tsum_eq (f := fun y : BiIdx (Fin m) (Fin m) => (y.2 j : ℝ) * ‖ψ y‖ ^ 2)
  intro y hy
  apply shB_range
  intro h0
  apply hy
  simp [h0]

lemma aAdag_sq_shA (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    ‖aAdag j ψ (shA j y)‖ ^ 2 = (y.1 j : ℝ) * ‖ψ y‖ ^ 2 + ‖ψ y‖ ^ 2 := by
  rw [aAdag_shA, norm_sqrt_mul_sq _ (by positivity)]; ring

lemma bBdag_sq_shB (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    ‖bBdag j ψ (shB j y)‖ ^ 2 = (y.2 j : ℝ) * ‖ψ y‖ ^ 2 + ‖ψ y‖ ^ 2 := by
  rw [bBdag_shB, norm_sqrt_mul_sq _ (by positivity)]; ring

lemma aAdag_out (j : Fin m) (x : BiIdx (Fin m) (Fin m)) (hx : x ∉ Set.range (shA j)) :
    aAdag j ψ x = 0 := by
  apply aAdag_zero
  by_contra h
  exact hx (shA_range j x h)

lemma bBdag_out (j : Fin m) (x : BiIdx (Fin m) (Fin m)) (hx : x ∉ Set.range (shB j)) :
    bBdag j ψ x = 0 := by
  apply bBdag_zero
  by_contra h
  exact hx (shB_range j x h)

lemma summ_aAdag (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x => ‖aAdag j ψ x‖ ^ 2) := by
  refine ((shA_inj j).summable_iff (f := fun x => ‖aAdag j ψ x‖ ^ 2)
    (fun x hx => by simp [aAdag_out ψ j x hx])).mp ?_
  refine ((summ_A1 ψ hE j).add hψ.summable).congr fun y => ?_
  simp only [Function.comp, aAdag_sq_shA]

lemma summ_bBdag (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x => ‖bBdag j ψ x‖ ^ 2) := by
  refine ((shB_inj j).summable_iff (f := fun x => ‖bBdag j ψ x‖ ^ 2)
    (fun x hx => by simp [bBdag_out ψ j x hx])).mp ?_
  refine ((summ_B1 ψ hE j).add hψ.summable).congr fun y => ?_
  simp only [Function.comp, bBdag_sq_shB]

lemma tsum_aAdag (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (j : Fin m) :
    ∑' x, ‖aAdag j ψ x‖ ^ 2 = NA ψ j + 1 := by
  rw [← (shA_inj j).tsum_eq (f := fun x => ‖aAdag j ψ x‖ ^ 2)]
  · simp_rw [aAdag_sq_shA]
    rw [(summ_A1 ψ hE j).tsum_add hψ.summable, hψ.tsum_eq]
    rfl
  · intro x hx
    by_contra h
    apply hx
    simp [aAdag_out ψ j x h]

lemma tsum_bBdag (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (j : Fin m) :
    ∑' x, ‖bBdag j ψ x‖ ^ 2 = NB ψ j + 1 := by
  rw [← (shB_inj j).tsum_eq (f := fun x => ‖bBdag j ψ x‖ ^ 2)]
  · simp_rw [bBdag_sq_shB]
    rw [(summ_B1 ψ hE j).tsum_add hψ.summable, hψ.tsum_eq]
    rfl
  · intro x hx
    by_contra h
    apply hx
    simp [bBdag_out ψ j x h]

end Sums

section Cross

variable {m : ℕ} (ψ : BiIdx (Fin m) (Fin m) → ℂ)

lemma cross_ab_shB (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    conj (aA j ψ (shB j y)) * bBdag j ψ (shB j y) = conj (conj (ψ y) * aA j (bB j ψ) y) := by
  rw [bBdag_shB, aA_apply, aA_apply, bB_apply]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, shA, shB]
  ring

lemma cross_ba_shA (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    conj (bB j ψ (shA j y)) * aAdag j ψ (shA j y) = conj (conj (ψ y) * aA j (bB j ψ) y) := by
  rw [aAdag_shA, bB_apply, aA_apply, bB_apply]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, shA, shB]
  ring

lemma summ_cross (u v : BiIdx (Fin m) (Fin m) → ℂ) (hu : Summable (fun x => ‖u x‖ ^ 2))
    (hv : Summable (fun x => ‖v x‖ ^ 2)) : Summable (fun x => conj (u x) * v x) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_)
    ((hu.add hv).div_const 2)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]

lemma tsum_cross_ab (j : Fin m) :
    ∑' x, conj (aA j ψ x) * bBdag j ψ x = conj (Sab ψ j) := by
  rw [← (shB_inj j).tsum_eq (f := fun x => conj (aA j ψ x) * bBdag j ψ x)]
  · simp_rw [cross_ab_shB ψ j]
    unfold Sab
    simp only [starRingEnd_apply]
    exact tsum_star.symm
  · intro x hx
    by_contra h
    apply hx
    simp [bBdag_out ψ j x h]

lemma tsum_cross_ba (j : Fin m) :
    ∑' x, conj (bB j ψ x) * aAdag j ψ x = conj (Sab ψ j) := by
  rw [← (shA_inj j).tsum_eq (f := fun x => conj (bB j ψ x) * aAdag j ψ x)]
  · simp_rw [cross_ba_shA ψ j]
    unfold Sab
    simp only [starRingEnd_apply]
    exact tsum_star.symm
  · intro x hx
    by_contra h
    apply hx
    simp [aAdag_out ψ j x h]

lemma sq_sub_expand (t : ℝ) (u v : ℂ) :
    ‖(t : ℂ) * u - v‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * t * (conj u * v).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_ofReal]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring

lemma eprExp_false (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (t : ℝ) (j : Fin m) :
    eprExp false t j j ψ = ENNReal.ofReal (t ^ 2 * NA ψ j + (NB ψ j + 1) - 2 * t * (Sab ψ j).re) := by
  have hexp : ∀ x, ‖eprOp false t j j ψ x‖ ^ 2 = t ^ 2 * ‖aA j ψ x‖ ^ 2 + ‖bBdag j ψ x‖ ^ 2 -
      2 * t * (conj (aA j ψ x) * bBdag j ψ x).re := by
    intro x
    have : eprOp false t j j ψ x = (t : ℂ) * aA j ψ x - bBdag j ψ x := by simp [eprOp]
    rw [this, sq_sub_expand]
  have hs1 := (summ_aA ψ hE j).mul_left (t ^ 2)
  have hs2 := summ_bBdag ψ hψ hE j
  have hs3 := summ_cross _ _ (summ_aA ψ hE j) (summ_bBdag ψ hψ hE j)
  have hs3re : Summable (fun x => (conj (aA j ψ x) * bBdag j ψ x).re) :=
    (Complex.reCLM.summable hs3)
  have hsum : Summable (fun x => ‖eprOp false t j j ψ x‖ ^ 2) := by
    simp_rw [hexp]; exact (hs1.add hs2).sub (hs3re.mul_left (2 * t))
  unfold eprExp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hsum]
  congr 1
  simp_rw [hexp]
  rw [(hs1.add hs2).tsum_sub (hs3re.mul_left _), hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
    tsum_aA, tsum_bBdag ψ hψ hE, ← Complex.re_tsum hs3, tsum_cross_ab, Complex.conj_re]

lemma eprExp_true (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (t : ℝ) (j : Fin m) :
    eprExp true t j j ψ = ENNReal.ofReal (t ^ 2 * NB ψ j + (NA ψ j + 1) - 2 * t * (Sab ψ j).re) := by
  have hexp : ∀ x, ‖eprOp true t j j ψ x‖ ^ 2 = t ^ 2 * ‖bB j ψ x‖ ^ 2 + ‖aAdag j ψ x‖ ^ 2 -
      2 * t * (conj (bB j ψ x) * aAdag j ψ x).re := by
    intro x
    have : eprOp true t j j ψ x = (t : ℂ) * bB j ψ x - aAdag j ψ x := by simp [eprOp]
    rw [this, sq_sub_expand]
  have hs1 := (summ_bB ψ hE j).mul_left (t ^ 2)
  have hs2 := summ_aAdag ψ hψ hE j
  have hs3 := summ_cross _ _ (summ_bB ψ hE j) (summ_aAdag ψ hψ hE j)
  have hs3re : Summable (fun x => (conj (bB j ψ x) * aAdag j ψ x).re) :=
    (Complex.reCLM.summable hs3)
  have hsum : Summable (fun x => ‖eprOp true t j j ψ x‖ ^ 2) := by
    simp_rw [hexp]; exact (hs1.add hs2).sub (hs3re.mul_left (2 * t))
  unfold eprExp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hsum]
  congr 1
  simp_rw [hexp]
  rw [(hs1.add hs2).tsum_sub (hs3re.mul_left _), hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
    tsum_bB, tsum_aAdag ψ hψ hE, ← Complex.re_tsum hs3, tsum_cross_ba, Complex.conj_re]

lemma Texp_eq (α β κ : Fin m → ℝ) :
    Texp α β κ ψ = ∑ j, (α j * NA ψ j + β j * NB ψ j - 2 * κ j * (Sab ψ j).re) := by
  unfold Texp
  simp_rw [tsum_aA, tsum_bB]
  rfl

end Cross

lemma ofReal_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.ofReal_add_le).trans (add_le_add le_rfl ih)

end WT2

theorem solution (m : ℕ) (hm : 1 ≤ m) (ψ : BiIdx (Fin m) (Fin m) → ℂ) (hψ : IsUnitVec ψ)
    (hE : energyVec ψ < ⊤) (q t : Fin m → ℝ) (hq : ∀ j, 0 < q j) (hqt : ∀ j, q j < t j)
    (ht : ∀ j, t j ≤ 1) (o : Fin m → Bool) :
    ENNReal.ofReal (∑ j, (calE (q j) + lam (q j) (t j) * dt (t j) (q j))) ≤
      entEntropy ψ + ∑ j, ENNReal.ofReal (lam (q j) (t j)) * eprExp (o j) (t j) j j ψ := by
  set L : Fin m → ℝ := fun j => lam (q j) (t j) with hL
  have hLpos : ∀ j, 0 < L j := fun j => WT2.lam_pos _ _ (hq j) (hqt j) (ht j)
  have htpos : ∀ j, 0 < t j := fun j => lt_trans (hq j) (hqt j)
  set α : Fin m → ℝ := fun j => if o j then L j else L j * t j ^ 2 with hαdef
  set β : Fin m → ℝ := fun j => if o j then L j * t j ^ 2 else L j with hβdef
  set κ : Fin m → ℝ := fun j => L j * t j with hκdef
  have hα : ∀ j, 0 < α j := by
    intro j; simp only [hαdef]; split_ifs
    · exact hLpos j
    · exact mul_pos (hLpos j) (pow_pos (htpos j) 2)
  have hβ : ∀ j, 0 < β j := by
    intro j; simp only [hβdef]; split_ifs
    · exact mul_pos (hLpos j) (pow_pos (htpos j) 2)
    · exact hLpos j
  have hκ : ∀ j, 0 < κ j := fun j => mul_pos (hLpos j) (htpos j)
  have hαβ : ∀ j, κ j ^ 2 ≤ α j * β j := by
    intro j; simp only [hαdef, hβdef, hκdef]; split_ifs <;> nlinarith
  have hS4 := AdessoEoF.theorem_S4 m α β κ hα hβ hκ hαβ
  simp only at hS4
  have hS := hS4.1 ψ hψ hE
  have hcal : ∀ j, Real.exp (-(calibW (α j) (β j) (κ j))) = q j := by
    intro j
    have hsum : α j + β j = lam (q j) (t j) * (t j ^ 2 + 1) := by
      simp only [hαdef, hβdef, hL]; split_ifs <;> ring
    rw [show κ j = lam (q j) (t j) * t j from rfl,
      WT2.calib_lam (q j) (t j) (α j) (β j) (hq j) (hqt j) (ht j) hsum, neg_neg,
      Real.exp_log (hq j)]
  simp only [hcal] at hS
  -- the EPR expectations
  set e : Fin m → ℝ := fun j => if o j then
      t j ^ 2 * WT2.NB ψ j + (WT2.NA ψ j + 1) - 2 * t j * (WT2.Sab ψ j).re
    else t j ^ 2 * WT2.NA ψ j + (WT2.NB ψ j + 1) - 2 * t j * (WT2.Sab ψ j).re with hedef
  have hepr : ∀ j, eprExp (o j) (t j) j j ψ = ENNReal.ofReal (e j) := by
    intro j
    simp only [hedef]
    cases o j
    · simp only [Bool.false_eq_true, if_false]; exact WT2.eprExp_false ψ hψ hE (t j) j
    · simp only [if_true]; exact WT2.eprExp_true ψ hψ hE (t j) j
  have hLe : ∀ j, L j * e j = α j * WT2.NA ψ j + β j * WT2.NB ψ j -
      2 * κ j * (WT2.Sab ψ j).re + L j := by
    intro j; simp only [hedef, hαdef, hβdef, hκdef]; split_ifs <;> ring
  have hT := WT2.Texp_eq ψ α β κ
  have hkey : ∀ j, calE (q j) + lam (q j) (t j) * dt (t j) (q j) =
      (-Real.log (1 - q j ^ 2) - κ j * q j) + L j := by
    intro j
    rw [← WT2.key_identity (q j) (t j) (hq j) (hqt j) (ht j)]
  -- reduce the right-hand side
  have hR : ENNReal.ofReal (∑ j, L j * e j) ≤
      ∑ j, ENNReal.ofReal (lam (q j) (t j)) * eprExp (o j) (t j) j j ψ := by
    refine (WT2.ofReal_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [hepr j, ← ENNReal.ofReal_mul (hLpos j).le]
  by_cases htop : entEntropy ψ = ⊤
  · rw [htop, top_add]; exact le_top
  set E := (entEntropy ψ).toReal with hEdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hEeq : entEntropy ψ = ENNReal.ofReal E := (ENNReal.ofReal_toReal htop).symm
  have hreal : ∑ j, (-Real.log (1 - q j ^ 2) - κ j * q j) ≤ E + Texp α β κ ψ := by
    rw [hEeq, EReal.coe_ennreal_ofReal, max_eq_left hE0, ← EReal.coe_add] at hS
    exact EReal.coe_le_coe_iff.mp hS
  have hsumLe : Texp α β κ ψ + ∑ j, L j = ∑ j, L j * e j := by
    rw [hT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (hLe j).symm
  calc ENNReal.ofReal (∑ j, (calE (q j) + lam (q j) (t j) * dt (t j) (q j)))
      ≤ ENNReal.ofReal (E + ∑ j, L j * e j) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_congr rfl fun j _ => hkey j, Finset.sum_add_distrib, ← hsumLe]
        linarith
    _ ≤ ENNReal.ofReal E + ENNReal.ofReal (∑ j, L j * e j) := ENNReal.ofReal_add_le
    _ ≤ entEntropy ψ + ∑ j, ENNReal.ofReal (lam (q j) (t j)) * eprExp (o j) (t j) j j ψ := by
        rw [hEeq]; exact add_le_add le_rfl hR
