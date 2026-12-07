-- Prove2me | solution 1 for CityGMW.gmw_zk
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:25:11.798173+00:00
-- url     : https://prove2.me/submissions/bb5c8e3a-fde3-4682-81e2-a86099233253

import Mathlib
import Definitions.hex_eb.hex_cd.Def_CityGMW

-- ===== GMWZKLemmas1 =====

namespace CityGMW
namespace ZKAux

/-! Averages and indicator functions. -/

noncomputable def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card Ω : ℝ)

open Classical in
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_of_true {p : Prop} (h : p) : ind p = 1 := by
  classical
  unfold ind; simp [h]

lemma ind_of_false {p : Prop} (h : ¬ p) : ind p = 0 := by
  classical
  unfold ind; simp [h]

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p
  · rw [ind_of_true h]; norm_num
  · rw [ind_of_false h]

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_of_true h]
  · rw [ind_of_false h]; norm_num

lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  rw [propext h]

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp [ind_of_true, ind_of_false, hp, hq]

lemma ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by
  by_cases hp : p <;> simp [ind_of_true, ind_of_false, hp]

lemma prob_eq_avg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = avg (fun x => ind (E x)) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : E x
  · rw [ind_of_true h]; simp [h]
  · rw [ind_of_false h]; simp [h]

lemma avg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, div_div]
  push_cast
  ring

lemma avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

lemma avg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  unfold avg
  have : (Fintype.card A : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := A); positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

lemma avg_mul_left {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_div_const {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun a => f a / c) = avg f / c := by
  unfold avg; rw [← Finset.sum_div, div_div, div_div, mul_comm]

lemma avg_nonneg {A : Type*} [Fintype A] (f : A → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (by positivity)

lemma avg_le_one {A : Type*} [Fintype A] (f : A → ℝ) (h : ∀ a, f a ≤ 1) : avg f ≤ 1 := by
  unfold avg
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h0 | h0
  · rw [h0]; simp
  · rw [div_le_one (by exact_mod_cast h0)]
    calc ∑ x, f x ≤ ∑ _x : A, (1 : ℝ) := Finset.sum_le_sum fun a _ => h a
      _ = _ := by simp

lemma prob_nonneg {A : Type*} [Fintype A] (E : A → Prop) : 0 ≤ prob E := by
  rw [prob_eq_avg]; exact avg_nonneg _ fun a => ind_nonneg _

lemma prob_le_one {A : Type*} [Fintype A] (E : A → Prop) : prob E ≤ 1 := by
  rw [prob_eq_avg]; exact avg_le_one _ fun a => ind_le_one _

lemma prob_congr {A : Type*} [Fintype A] {E F : A → Prop} (h : ∀ a, E a ↔ F a) :
    prob E = prob F := by
  have : E = F := funext fun a => propext (h a)
  rw [this]

lemma prob_comp_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (E : B → Prop) :
    prob (fun a => E (e a)) = prob E := by
  rw [prob_eq_avg, prob_eq_avg]
  exact avg_equiv e (fun b => ind (E b))

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    prob (fun w : A × B => E w.1) = prob E := by
  rw [prob_eq_avg, prob_eq_avg, avg_prod]
  simp only [avg_const]

lemma prob_not {A : Type*} [Fintype A] [Nonempty A] (E : A → Prop) :
    prob (fun a => ¬ E a) = 1 - prob E := by
  rw [prob_eq_avg, prob_eq_avg]
  simp only [ind_not]
  unfold avg
  have : (Fintype.card A : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := A); positivity
  rw [Finset.sum_sub_distrib]
  simp
  field_simp

/-! Real-number inequalities. -/

lemma abs_pow_sub_pow_le' {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ j : ℕ, |x ^ j - y ^ j| ≤ j * |x - y|
  | 0 => by simp
  | j + 1 => by
    have ih := abs_pow_sub_pow_le' hx0 hx1 hy0 hy1 j
    have e : x ^ (j+1) - y ^ (j+1) = x * (x^j - y^j) + y^j * (x - y) := by ring
    rw [e]
    have h1 : |x * (x^j - y^j)| ≤ |x^j - y^j| := by
      rw [abs_mul, abs_of_nonneg hx0]; exact mul_le_of_le_one_left (abs_nonneg _) hx1
    have h2 : |y^j * (x - y)| ≤ |x - y| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy0 hy1)
    calc _ ≤ |x * (x^j - y^j)| + |y^j * (x - y)| := abs_add_le _ _
      _ ≤ j * |x-y| + |x-y| := by linarith
      _ = ((j+1:ℕ):ℝ) * |x - y| := by push_cast; ring

lemma sum_range_cast_id (t : ℕ) : ∑ j ∈ Finset.range t, (j : ℝ) = t * (t - 1) / 2 := by
  induction t with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma geom_abs_diff {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (t : ℕ) :
    |∑ j ∈ Finset.range t, x ^ j - ∑ j ∈ Finset.range t, y ^ j| ≤
      t * (t - 1) / 2 * |x - y| := by
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j ∈ Finset.range t, |x ^ j - y ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range t, (j : ℝ) * |x - y| :=
        Finset.sum_le_sum fun j _ => abs_pow_sub_pow_le' hx0 hx1 hy0 hy1 j
    _ = _ := by rw [← Finset.sum_mul, sum_range_cast_id]

lemma alg_bound (m R q sD dB : ℝ) (t : ℕ) (hm : 1 ≤ m) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 ≤ dB) (hd1 : dB ≤ 1) :
    |R - ((∑ j ∈ Finset.range t, q ^ j) * sD + q ^ t * dB)| ≤
      2 * (1 - 1 / m) ^ t + ((t : ℝ) * (t - 1) / (2 * m) + t) * |(1 - q) - 1 / m| +
      (t : ℝ) * |sD - R / m| := by
  have hm0 : 0 < m := by linarith
  set q0 := 1 - 1 / m with hq0def
  have hinv : 0 ≤ 1 / m := by positivity
  have hinv1 : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm
  have hq00 : 0 ≤ q0 := by rw [hq0def]; linarith
  have hq01 : q0 ≤ 1 := by rw [hq0def]; linarith
  set G := ∑ j ∈ Finset.range t, q ^ j with hGdef
  set G0 := ∑ j ∈ Finset.range t, q0 ^ j with hG0def
  have hG0 : G0 = m * (1 - q0 ^ t) := by
    have h := geom_sum_mul q0 t
    rw [← hG0def] at h
    have h1 : q0 - 1 = -(1 / m) := by rw [hq0def]; ring
    rw [h1] at h
    field_simp at h
    linarith
  set δ := |q - q0| with hδdef
  have hδ : |(1 - q) - 1 / m| = δ := by
    rw [hδdef, hq0def, ← abs_neg]; ring_nf
  rw [hδ]
  have hGG : |G0 - G| ≤ t * (t - 1) / 2 * δ := by
    rw [abs_sub_comm, hδdef]; exact geom_abs_diff hq0 hq1 hq00 hq01 t
  have hGn : 0 ≤ G := Finset.sum_nonneg fun j _ => pow_nonneg hq0 j
  have hGt : G ≤ t := by
    calc G ≤ ∑ _j ∈ Finset.range t, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => pow_le_one₀ hq0 hq1
      _ = t := by simp
  have hqt : q ^ t ≤ q0 ^ t + t * δ := by
    have := abs_pow_sub_pow_le' hq0 hq1 hq00 hq01 t
    have := le_abs_self (q ^ t - q0 ^ t)
    linarith
  have hid : R - (G * sD + q ^ t * dB) =
      R * q0 ^ t + (R / m) * (G0 - G) - G * (sD - R / m) - q ^ t * dB := by
    rw [hG0]; field_simp; ring
  rw [hid]
  have a1 : |R * q0 ^ t| ≤ q0 ^ t := by
    rw [abs_of_nonneg (mul_nonneg hR0 (pow_nonneg hq00 _))]
    exact mul_le_of_le_one_left (pow_nonneg hq00 _) hR1
  have a2 : |(R / m) * (G0 - G)| ≤ t * (t - 1) / (2 * m) * δ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hR0 hm0.le)]
    have hR' : R / m ≤ 1 / m := div_le_div_of_nonneg_right hR1 hm0.le
    have hx : 0 ≤ (t : ℝ) * (t - 1) / 2 * δ := le_trans (abs_nonneg _) hGG
    calc R / m * |G0 - G| ≤ (1 / m) * (t * (t - 1) / 2 * δ) :=
          mul_le_mul hR' hGG (abs_nonneg _) hinv
      _ = _ := by field_simp
  have a3 : |G * (sD - R / m)| ≤ t * |sD - R / m| := by
    rw [abs_mul, abs_of_nonneg hGn]
    exact mul_le_mul_of_nonneg_right hGt (abs_nonneg _)
  have a4 : |q ^ t * dB| ≤ q0 ^ t + t * δ := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq0 _) hd0)]
    have : q ^ t * dB ≤ q ^ t := mul_le_of_le_one_right (pow_nonneg hq0 _) hd1
    linarith
  have tri : |R * q0 ^ t + (R / m) * (G0 - G) - G * (sD - R / m) - q ^ t * dB| ≤
      |R * q0 ^ t| + |(R / m) * (G0 - G)| + |G * (sD - R / m)| + |q ^ t * dB| := by
    calc _ ≤ |R * q0 ^ t + (R / m) * (G0 - G) - G * (sD - R / m)| + |q ^ t * dB| :=
          abs_sub _ _
      _ ≤ |R * q0 ^ t + (R / m) * (G0 - G)| + |G * (sD - R / m)| + |q ^ t * dB| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  have e2 : ((t : ℝ) * (t - 1) / (2 * m) + t) * δ =
      t * (t - 1) / (2 * m) * δ + t * δ := by ring
  rw [e2]
  linarith

end ZKAux
end CityGMW

-- ===== GMWZKLemmas2 =====

namespace CityGMW
namespace ZKAux

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

lemma zkSim_zero (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E)
    (s : Fin 0 → AttemptCoins Cm Vf) : zkSim Cm Vf 0 s = none := by
  simp [zkSim]

lemma zkSim_cons (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E) (t : ℕ)
    (a : AttemptCoins Cm Vf) (s : Fin t → AttemptCoins Cm Vf) :
    zkSim Cm Vf (t + 1) (Fin.cons a s) =
      if attempt Cm Vf a = none then zkSim Cm Vf t s else attempt Cm Vf a := by
  unfold zkSim
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.findSome?_cons, id]
  cases attempt Cm Vf a <;> simp

/-- Probability that an attempt fails. -/
noncomputable def qFail (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E) : ℝ :=
  prob (fun a : AttemptCoins Cm Vf => attempt Cm Vf a = none)

/-- Probability that an attempt succeeds and `D` accepts its output. -/
noncomputable def sAcc (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E)
    (D : Distinguisher (Option (View Cm Vf))) : ℝ :=
  prob (fun w : D.C × AttemptCoins Cm Vf =>
    attempt Cm Vf w.2 ≠ none ∧ D.run w.1 (attempt Cm Vf w.2) = true)

noncomputable def dBot (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E)
    (D : Distinguisher (Option (View Cm Vf))) : ℝ :=
  prob (fun γ : D.C => D.run γ none = true)

lemma sim_fixed (Cm : Commit) {E : Finset (V × V)} [Nonempty (Edge E)]
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) (γ : D.C) (t : ℕ) :
    prob (fun s : Fin t → AttemptCoins Cm Vf => D.run γ (zkSim Cm Vf t s) = true) =
      (∑ j ∈ Finset.range t, qFail Cm Vf ^ j) *
          prob (fun a : AttemptCoins Cm Vf =>
            attempt Cm Vf a ≠ none ∧ D.run γ (attempt Cm Vf a) = true) +
        qFail Cm Vf ^ t * ind (D.run γ none = true) := by
  induction t with
  | zero =>
    simp only [zkSim_zero, Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, one_mul,
      zero_add]
    rw [prob_eq_avg, avg_const]
  | succ t ih =>
    rw [← prob_comp_equiv (Fin.consEquiv (fun _ => AttemptCoins Cm Vf))
      (fun s => D.run γ (zkSim Cm Vf (t + 1) s) = true)]
    change prob (fun a : AttemptCoins Cm Vf × (Fin t → AttemptCoins Cm Vf) =>
      D.run γ (zkSim Cm Vf (t + 1) (Fin.cons a.1 a.2)) = true) = _
    simp only [zkSim_cons]
    rw [prob_eq_avg, avg_prod]
    have key : ∀ a : AttemptCoins Cm Vf,
        avg (fun s : Fin t → AttemptCoins Cm Vf => ind (D.run γ
          (if attempt Cm Vf a = none then zkSim Cm Vf t s else attempt Cm Vf a) = true)) =
        ind (attempt Cm Vf a = none) *
            prob (fun s : Fin t → AttemptCoins Cm Vf => D.run γ (zkSim Cm Vf t s) = true) +
          ind (attempt Cm Vf a ≠ none ∧ D.run γ (attempt Cm Vf a) = true) := by
      intro a
      by_cases h : attempt Cm Vf a = none
      · rw [ind_of_true h, ind_of_false (fun h' => h'.1 h), one_mul, add_zero, prob_eq_avg]
        simp only [h, if_true]
      · simp only [if_neg h]
        rw [ind_of_false h, zero_mul, zero_add, avg_const]
        exact ind_congr ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    simp only [key]
    rw [avg_add, ← prob_eq_avg]
    have : avg (fun a : AttemptCoins Cm Vf => ind (attempt Cm Vf a = none) *
        prob (fun s : Fin t → AttemptCoins Cm Vf => D.run γ (zkSim Cm Vf t s) = true)) =
        qFail Cm Vf *
          prob (fun s : Fin t → AttemptCoins Cm Vf => D.run γ (zkSim Cm Vf t s) = true) := by
      simp_rw [mul_comm (ind _)]
      rw [avg_mul_left, mul_comm]
      simp only [qFail, prob_eq_avg]
    rw [this, ih, geom_sum_succ, pow_succ]
    ring

lemma sim_formula (Cm : Commit) {E : Finset (V × V)} [Nonempty (Edge E)]
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) (t : ℕ) :
    prob (fun w : D.C × (Fin t → AttemptCoins Cm Vf) =>
      D.run w.1 (zkSim Cm Vf t w.2) = true) =
      (∑ j ∈ Finset.range t, qFail Cm Vf ^ j) * sAcc Cm Vf D +
        qFail Cm Vf ^ t * dBot Cm Vf D := by
  rw [prob_eq_avg, avg_prod]
  simp only [← prob_eq_avg]
  simp only [sim_fixed]
  rw [avg_add, avg_mul_left, avg_mul_left, sAcc, dBot, prob_eq_avg (E := fun γ => _),
    prob_eq_avg, avg_prod]
  simp only [← prob_eq_avg]

end ZKAux
end CityGMW

-- ===== GMWZKLemmas3 =====

namespace CityGMW
namespace ZKAux

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

lemma perm_exists : ∀ a b : Fin 3, a ≠ b → ∃ τ : Equiv.Perm (Fin 3), τ 0 = a ∧ τ 1 = b := by
  decide

/-- The swap of the coin vectors `r'` and `r` on the endpoints of `e`. -/
def swapCoins (Cm : Commit) {E : Finset (V × V)} (e : Edge E) (p : (V → Cm.ρ) × (V → Cm.ρ)) :
    (V → Cm.ρ) × (V → Cm.ρ) :=
  (fun v => if v = e.1.1 ∨ v = e.1.2 then p.1 v else p.2 v,
    fun v => if v = e.1.1 ∨ v = e.1.2 then p.2 v else p.1 v)

lemma swapCoins_invol (Cm : Commit) {E : Finset (V × V)} (e : Edge E)
    (p : (V → Cm.ρ) × (V → Cm.ρ)) : swapCoins Cm e (swapCoins Cm e p) = p := by
  obtain ⟨p1, p2⟩ := p
  unfold swapCoins
  ext v <;> by_cases hv : v = e.1.1 ∨ v = e.1.2 <;> simp [hv]

/-- The swap on the coins of the vector-hiding experiment for `zkRed`. -/
def swapT (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E)
    (D : Distinguisher (Option (View Cm Vf))) (w : (D.C × AttemptCoins Cm Vf) × (V → Cm.ρ)) :
    (D.C × AttemptCoins Cm Vf) × (V → Cm.ρ) :=
  ((w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2.1,
      (swapCoins Cm w.1.2.2.1 (w.1.2.2.2.2, w.2)).1),
    (swapCoins Cm w.1.2.2.1 (w.1.2.2.2.2, w.2)).2)

lemma swapT_invol (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E)
    (D : Distinguisher (Option (View Cm Vf))) : Function.Involutive (swapT Cm Vf D) := by
  intro w
  have h := swapCoins_invol Cm w.1.2.2.1 (w.1.2.2.2.2, w.2)
  unfold swapT
  simp only [Prod.mk.eta]
  rw [h]

noncomputable def swapE (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E)
    (D : Distinguisher (Option (View Cm Vf))) : Equiv.Perm ((D.C × AttemptCoins Cm Vf) × (V → Cm.ρ)) :=
  Function.Involutive.toPerm _ (swapT_invol Cm Vf D)

lemma world0 (Cm : Commit) (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ)
    [Nonempty (Edge E)] (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) :
    prob (fun w : (zkRed Cm φ Vf D).Ω × (V → Cm.ρ) =>
      (zkRed Cm φ Vf D).guess w.1
        (fun v => Cm.com (((zkRed Cm φ Vf D).choose w.1).1 v) (w.2 v)) = true) =
      sAcc Cm Vf D := by
  classical
  let tau : Edge E → Equiv.Perm (Fin 3) := fun e =>
    Classical.choose (perm_exists _ _ (hφ e.1 e.2))
  have htau : ∀ e : Edge E, tau e 0 = φ e.1.1 ∧ tau e 1 = φ e.1.2 := fun e =>
    Classical.choose_spec (perm_exists _ _ (hφ e.1 e.2))
  let cm0 : Edge E → Equiv.Perm (Fin 3) → (V → Cm.ρ) → V → Cm.C := fun e π r v =>
    Cm.com (if v = e.1.1 ∨ v = e.1.2 then π (φ v) else 0) (r v)
  let Ev' : D.C × AttemptCoins Cm Vf → Prop := fun x =>
    Vf.chal x.2.1 (cm0 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = x.2.2.1 ∧
    D.run x.1 (some (x.2.1, cm0 x.2.2.1 x.2.2.2.1 x.2.2.2.2,
      ((x.2.2.2.1 (φ x.2.2.1.1.1), x.2.2.2.2 x.2.2.1.1.1),
       (x.2.2.2.1 (φ x.2.2.1.1.2), x.2.2.2.2 x.2.2.1.1.2)))) = true
  have step1 : prob (fun w : (zkRed Cm φ Vf D).Ω × (V → Cm.ρ) =>
      (zkRed Cm φ Vf D).guess w.1
        (fun v => Cm.com (((zkRed Cm φ Vf D).choose w.1).1 v) (w.2 v)) = true) =
      prob (fun w => Ev' (swapE Cm Vf D w).1) := by
    apply prob_congr
    rintro ⟨⟨γ, ω, e, π, r'⟩, r⟩
    have hcm : (fun v => if v = e.1.1 ∨ v = e.1.2 then Cm.com (π (φ v)) (r' v)
        else Cm.com (if v = e.1.1 ∨ v = e.1.2 then π (φ v) else 0) (r v)) =
        cm0 e π (fun v => if v = e.1.1 ∨ v = e.1.2 then r' v else r v) := by
      funext v
      by_cases hv : v = e.1.1 ∨ v = e.1.2 <;> simp [cm0, hv]
    simp only [swapE, Function.Involutive.coe_toPerm, swapT, swapCoins, Ev', zkRed,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [hcm]
    simp
  rw [step1, prob_comp_equiv (swapE Cm Vf D) (fun w => Ev' w.1), prob_fst]
  let G : D.C × AttemptCoins Cm Vf ≃ D.C × AttemptCoins Cm Vf :=
    { toFun := fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1 * tau x.2.2.1, x.2.2.2.2)
      invFun := fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1 * (tau x.2.2.1)⁻¹, x.2.2.2.2)
      left_inv := by rintro ⟨γ, ω, e, π, r⟩; simp
      right_inv := by rintro ⟨γ, ω, e, π, r⟩; simp }
  have step2 : prob Ev' = prob (fun x => (fun y : D.C × AttemptCoins Cm Vf =>
      attempt Cm Vf y.2 ≠ none ∧ D.run y.1 (attempt Cm Vf y.2) = true) (G x)) := by
    apply prob_congr
    rintro ⟨γ, ω, e, π, r⟩
    have hne : e.1.1 ≠ e.1.2 := fun h => hφ e.1 e.2 (by rw [h])
    have hψ : ∀ v, (if v = e.1.1 ∨ v = e.1.2 then π (φ v) else 0) =
        simColoring e (π * tau e) v := by
      intro v
      unfold simColoring
      by_cases h1 : v = e.1.1
      · subst h1; simp [(htau e).1]
      · by_cases h2 : v = e.1.2
        · subst h2; simp [h1, (htau e).2]
        · simp [h1, h2]
    have hcm : cm0 e π r = fun v => Cm.com (simColoring e (π * tau e) v) (r v) := by
      funext v; simp only [cm0, hψ]
    have hu : simColoring e (π * tau e) e.1.1 = π (φ e.1.1) := by
      rw [← hψ]; simp
    have hw : simColoring e (π * tau e) e.1.2 = π (φ e.1.2) := by
      rw [← hψ]; simp
    simp only [Ev', G, Equiv.coe_fn_mk, attempt]
    rw [hcm, hu, hw]
    by_cases hc : Vf.chal ω (fun v => Cm.com (simColoring e (π * tau e) v) (r v)) = e
    · simp [hc]
    · simp [hc]
  rw [step2, prob_comp_equiv G (fun y : D.C × AttemptCoins Cm Vf =>
      attempt Cm Vf y.2 ≠ none ∧ D.run y.1 (attempt Cm Vf y.2) = true)]
  rfl

/-- Acceptance probability of `D` on the real view. -/
noncomputable def realAcc (Cm : Commit) {E : Finset (V × V)} (φ : V → Fin 3)
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) : ℝ :=
  prob (fun w : D.C × Vf.Ω × Equiv.Perm (Fin 3) × (V → Cm.ρ) =>
      D.run w.1 (some (realView Cm φ Vf w.2.1 w.2.2.1 w.2.2.2)) = true)

lemma avg_edge_eq {E : Finset (V × V)} (c : Edge E) (P : Prop) :
    avg (fun e : Edge E => ind (c = e ∧ P)) = ind P / (E.card : ℝ) := by
  classical
  unfold avg
  have h : ∀ e : Edge E, ind (c = e ∧ P) = if c = e then ind P else 0 := by
    intro e
    by_cases hc : c = e
    · simp only [hc, if_true]; exact ind_congr (by simp)
    · rw [if_neg hc]; exact ind_of_false (fun h => hc h.1)
  simp only [h]
  rw [Finset.sum_ite_eq]
  simp

lemma world1 (Cm : Commit) (E : Finset (V × V)) (φ : V → Fin 3)
    [Nonempty (Edge E)] (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) :
    prob (fun w : (zkRed Cm φ Vf D).Ω × (V → Cm.ρ) =>
      (zkRed Cm φ Vf D).guess w.1
        (fun v => Cm.com (((zkRed Cm φ Vf D).choose w.1).2 v) (w.2 v)) = true) =
      realAcc Cm φ Vf D / (E.card : ℝ) := by
  classical
  let Ev' : D.C × AttemptCoins Cm Vf → Prop := fun x =>
    Vf.chal x.2.1 (honestCommit Cm φ x.2.2.2.1 x.2.2.2.2) = x.2.2.1 ∧
    D.run x.1 (some (realView Cm φ Vf x.2.1 x.2.2.2.1 x.2.2.2.2)) = true
  have step1 : prob (fun w : (zkRed Cm φ Vf D).Ω × (V → Cm.ρ) =>
      (zkRed Cm φ Vf D).guess w.1
        (fun v => Cm.com (((zkRed Cm φ Vf D).choose w.1).2 v) (w.2 v)) = true) =
      prob (fun w => Ev' (swapE Cm Vf D w).1) := by
    apply prob_congr
    rintro ⟨⟨γ, ω, e, π, r'⟩, r⟩
    have hcm : (fun v => if v = e.1.1 ∨ v = e.1.2 then Cm.com (π (φ v)) (r' v)
        else Cm.com (π (φ v)) (r v)) =
        honestCommit Cm φ π (fun v => if v = e.1.1 ∨ v = e.1.2 then r' v else r v) := by
      funext v
      by_cases hv : v = e.1.1 ∨ v = e.1.2 <;> simp [honestCommit, hv]
    simp only [swapE, Function.Involutive.coe_toPerm, swapT, swapCoins, Ev', zkRed,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [hcm]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      unfold realView
      rw [h1]
      convert h2 using 4; simp [honestOpen]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      unfold realView at h2
      rw [h1] at h2
      convert h2 using 4; simp [honestOpen]
  rw [step1, prob_comp_equiv (swapE Cm Vf D) (fun w => Ev' w.1), prob_fst]
  let reo : (D.C × Vf.Ω × Equiv.Perm (Fin 3) × (V → Cm.ρ)) × Edge E ≃
      D.C × AttemptCoins Cm Vf :=
    { toFun := fun x => (x.1.1, x.1.2.1, x.2, x.1.2.2.1, x.1.2.2.2)
      invFun := fun y => ((y.1, y.2.1, y.2.2.2.1, y.2.2.2.2), y.2.2.1)
      left_inv := by rintro ⟨⟨γ, ω, π, r⟩, e⟩; rfl
      right_inv := by rintro ⟨γ, ω, e, π, r⟩; rfl }
  rw [← prob_comp_equiv reo Ev', prob_eq_avg, avg_prod]
  simp only [Ev', reo, Equiv.coe_fn_mk, avg_edge_eq]
  rw [avg_div_const, realAcc, prob_eq_avg]

end ZKAux
end CityGMW

-- ===== GMWZK =====

namespace CityGMW

open ZKAux in
theorem gmw_zk {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ) [Nonempty (Edge E)]
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) (t : ℕ) :
    advZK Cm φ Vf t D ≤
      2 * (1 - 1 / (E.card : ℝ)) ^ t +
      ((t : ℝ) * (t - 1) / (2 * E.card) + t) * advVHide Cm (zkRed Cm φ Vf (Distinguisher.one _)) +
      (t : ℝ) * advVHide Cm (zkRed Cm φ Vf D) := by
  have hadvD : advVHide Cm (zkRed Cm φ Vf D) =
      |sAcc Cm Vf D - realAcc Cm φ Vf D / (E.card : ℝ)| := by
    unfold advVHide; rw [world0 Cm E φ hφ Vf D, world1 Cm E φ Vf D]
  have hs : sAcc Cm Vf (Distinguisher.one _) = 1 - qFail Cm Vf := by
    unfold sAcc qFail
    rw [← prob_not]
    rw [← prob_fst (B := (Distinguisher.one (Option (View Cm Vf))).C)
      (fun a : AttemptCoins Cm Vf => ¬ attempt Cm Vf a = none)]
    rw [← prob_comp_equiv (Equiv.prodComm _ _)
      (fun w : AttemptCoins Cm Vf × (Distinguisher.one (Option (View Cm Vf))).C =>
        ¬ attempt Cm Vf w.1 = none)]
    apply prob_congr
    intro w
    simp [Distinguisher.one]
    rfl
  have hr : realAcc Cm φ Vf (Distinguisher.one _) = 1 := by
    unfold realAcc
    rw [prob_eq_avg]
    simp only [Distinguisher.one]
    simp only [ind_of_true trivial]
    exact avg_const 1
  have hadv1 : advVHide Cm (zkRed Cm φ Vf (Distinguisher.one _)) =
      |(1 - qFail Cm Vf) - 1 / (E.card : ℝ)| := by
    unfold advVHide
    rw [world0 Cm E φ hφ Vf (Distinguisher.one _), world1 Cm E φ Vf (Distinguisher.one _), hs, hr]
  have hsim := sim_formula Cm Vf D t
  unfold advZK
  rw [hsim, hadvD, hadv1]
  have hm : (1 : ℝ) ≤ E.card := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (Edge E))
    have : 0 < E.card := Finset.card_pos.mpr ⟨e.1, e.2⟩
    exact_mod_cast this
  exact alg_bound (E.card : ℝ) (realAcc Cm φ Vf D) (qFail Cm Vf) (sAcc Cm Vf D)
    (dBot Cm Vf D) t hm (prob_nonneg _) (prob_le_one _) (prob_nonneg _) (prob_le_one _)
    (prob_nonneg _) (prob_le_one _)

end CityGMW


open CityGMW in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ) [Nonempty (Edge E)]
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) (t : ℕ) :
    advZK Cm φ Vf t D ≤
      2 * (1 - 1 / (E.card : ℝ)) ^ t +
      ((t : ℝ) * (t - 1) / (2 * E.card) + t) * advVHide Cm (zkRed Cm φ Vf (Distinguisher.one _)) +
      (t : ℝ) * advVHide Cm (zkRed Cm φ Vf D) := by
  apply CityGMW.gmw_zk <;> assumption
