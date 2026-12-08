-- Prove2me | solution 1 for CityOneMore.ros_attack
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:45:53.031403+00:00
-- url     : https://prove2.me/submissions/b33430c4-b42a-4857-8963-5eab0e4899ea

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

/-! ### from Basic -/
namespace CityOneMore.Sol

open Classical in
lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases (Fintype.card Ω).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  gcongr
  exact h _

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    prob (fun w : A × B => E w.1) = prob E := by
  classical
  unfold prob
  have hc : (Finset.univ.filter (fun w : A × B => E w.1)).card =
      (Finset.univ.filter E).card * Fintype.card B := by
    rw [← Finset.card_univ, ← Finset.card_product, ← Finset.filter_product_left,
      Finset.univ_product_univ]
  rw [hc, Fintype.card_prod]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma prob_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold prob; congr

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  congr 1; funext w; exact propext (h w)

open Classical in
/-- Independence lower bound on a product space. -/
lemma prob_prod_ge {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop)
    (F : A → B → Prop) (α : ℝ) (h : ∀ a, E a → α ≤ prob (F a)) :
    α * prob E ≤ prob (fun w : A × B => E w.1 ∧ F w.1 w.2) := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rcases (Fintype.card A).eq_zero_or_pos with hA | hA
  · simp [hA]
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  rw [Nat.cast_mul, mul_div_assoc', div_le_div_iff₀ hA' (by positivity), Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  by_cases hE : E a
  · have hb := h a hE
    rw [prob_eq_sum, le_div_iff₀ hB] at hb
    have : (∑ y, if F a y then (1 : ℝ) else 0) =
        ∑ y, if (E (a, y).1 ∧ F (a, y).1 (a, y).2) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun y _ => by simp [hE])
    have h2 : (α * 1) * ((Fintype.card A : ℝ) * Fintype.card B) ≤
        (∑ y, if F a y then (1 : ℝ) else 0) * Fintype.card A := by nlinarith
    calc _ = α * 1 * ((Fintype.card A : ℝ) * Fintype.card B) := by rw [if_pos hE]
      _ ≤ _ := h2
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl (fun y _ => by by_cases hF : F a y <;> simp [hE, hF])
  · simp [hE]

/-! ## OComp lemmas -/

lemma run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (k : α → OComp Q R β) (s : S) :
    (c.bind k).run O s = (k (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k' ih => exact ih _ _

end CityOneMore.Sol

/-! ### from Ros -/
namespace CityOneMore.Sol

lemma count_mapL {Q R A : Type} (h : Q → R) (q : A → Q) (l : List A) (s : ℕ) :
    (OComp.mapL (fun j => OComp.query (q j) OComp.ret) l).run
      (fun (s : ℕ) x => (h x, s + 1)) s = (l.map (fun j => h (q j)), s + l.length) := by
  induction l generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [OComp.mapL, OComp.bind, OComp.run, run_bind, ih, List.map_cons,
      List.length_cons]
    congr 1
    omega

lemma getD_map_finRange {ℓ : ℕ} {R : Type} (f : Fin ℓ → R) (j : Fin ℓ) (d : R) :
    ((List.finRange ℓ).map f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

lemma digit_sum (n ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, 2 ^ j * (if n.testBit j then 1 else 0) = n % 2 ^ ℓ := by
  induction ℓ with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    have : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : n / 2 ^ k % 2 = 1
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

section
variable (p ℓ : ℕ) [Fact p.Prime]

/-- Result of the attack, first branch. -/
def out1 (h : RVec p ℓ → ZMod p) (j0 : Fin ℓ) : (Fin (ℓ + 1) → RVec p ℓ) × RVec p ℓ :=
  (fun i => if hi : i.val < ℓ then Pi.single ⟨i.val, hi⟩ 1 else Pi.single j0 2,
    fun j => h (Pi.single j 1))

/-- Result of the attack, main branch. -/
def out2 (h : RVec p ℓ → ZMod p) : (Fin (ℓ + 1) → RVec p ℓ) × RVec p ℓ :=
  let c0 : RVec p ℓ := fun j => h (Pi.single j 1)
  let c1 : RVec p ℓ := fun j => h (Pi.single j 2) * (2 : ZMod p)⁻¹
  let ρs : RVec p ℓ := fun j => 2 ^ j.val * (c1 j - c0 j)⁻¹
  let y : ZMod p := h ρs - ∑ j, 2 ^ j.val * c0 j * (c1 j - c0 j)⁻¹
  (fun i => if hi : i.val < ℓ then
        Pi.single ⟨i.val, hi⟩ (if y.val.testBit i.val then 2 else 1) else ρs,
    fun j => if y.val.testBit j.val then c1 j else c0 j)

lemma ros_run (h : RVec p ℓ → ZMod p) :
    (rosAttack p ℓ).count h =
      match (List.finRange ℓ).find?
        (fun j => decide (h (Pi.single j 1) = h (Pi.single j 2) * (2 : ZMod p)⁻¹)) with
      | some j0 => (out1 p ℓ h j0, 2 * ℓ)
      | none => (out2 p ℓ h, 2 * ℓ + 1) := by
  unfold rosAttack OComp.count
  rw [run_bind, count_mapL, run_bind, count_mapL]
  simp only [getD_map_finRange, List.length_finRange, zero_add]
  split
  · rename_i j0 hj
    rw [hj]
    simp only [OComp.run, out1]
    refine Prod.ext rfl ?_
    show _ + _ = _
    omega
  · rename_i hj
    rw [hj]
    simp only [OComp.run, out2]
    refine Prod.ext rfl ?_
    show _ + _ + 1 = _
    omega

theorem ros_attack' (hp : 2 < p) (hℓ : p ≤ 2 ^ ℓ) (h : RVec p ℓ → ZMod p) :
    rosValid h ((rosAttack p ℓ).count h).1.1 ((rosAttack p ℓ).count h).1.2 ∧
      ((rosAttack p ℓ).count h).2 ≤ 2 * ℓ + 1 := by
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h21 : (2 : ZMod p) ≠ 1 := by
    intro h2
    have : (1 : ZMod p) = 0 := by linear_combination h2
    exact one_ne_zero this
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hc
    have : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases this with rfl | rfl <;> simp at hℓ <;> omega
  have hsingle : ∀ (i : Fin ℓ) (v : ZMod p) (c : RVec p ℓ),
      ∑ j, (Pi.single i v : RVec p ℓ) j * c j = v * c i := by
    intro i v c
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [ros_run]
  split
  · rename_i j0 hj
    have hj0 := List.find?_some hj
    simp only [decide_eq_true_eq] at hj0
    refine ⟨⟨?_, ?_⟩, by dsimp only; omega⟩
    · -- injectivity
      intro a b hab
      simp only [out1] at hab
      by_cases ha : a.val < ℓ <;> by_cases hb : b.val < ℓ
      · simp only [ha, hb, dif_pos] at hab
        have := congrFun hab ⟨a.val, ha⟩
        simp only [Pi.single_eq_same, Pi.single_apply] at this
        split_ifs at this with hc
        · exact Fin.ext (by simpa using congrArg Fin.val hc)
        · exact absurd this one_ne_zero
      · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
        have := congrFun hab j0
        simp only [Pi.single_eq_same, Pi.single_apply] at this
        split_ifs at this with hc
        · exact absurd this.symm h21
        · exact absurd this.symm h20
      · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
        have := congrFun hab j0
        simp only [Pi.single_eq_same, Pi.single_apply] at this
        split_ifs at this with hc
        · exact absurd this h21
        · exact absurd this h20
      · exact Fin.ext (by omega)
    · intro i
      simp only [out1]
      by_cases hi : i.val < ℓ
      · simp only [hi, dif_pos]; rw [hsingle]; simp
      · simp only [hi, dif_neg, not_false_eq_true]; rw [hsingle, hj0]; field_simp
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    have hd : ∀ j : Fin ℓ, h (Pi.single j 2) * (2 : ZMod p)⁻¹ - h (Pi.single j 1) ≠ 0 := by
      intro j hc
      have := hnone j (List.mem_finRange j)
      simp only [decide_eq_true_eq] at this
      exact this (by linear_combination -hc)
    have h2pow : ∀ k : ℕ, (2 : ZMod p) ^ k ≠ 0 := fun k => pow_ne_zero k h20
    refine ⟨⟨?_, ?_⟩, by dsimp only; omega⟩
    · intro a b hab
      simp only [out2] at hab
      have hv : ∀ n : ℕ, (if n.testBit 0 then (2 : ZMod p) else 1) ≠ 0 ∧ True := fun n => by
        split_ifs <;> simp [h20]
      have hval : ∀ (c : Bool), (if c then (2 : ZMod p) else 1) ≠ 0 := by
        intro c; cases c <;> simp [h20]
      by_cases ha : a.val < ℓ <;> by_cases hb : b.val < ℓ
      · simp only [ha, hb, dif_pos] at hab
        by_cases hc : (⟨a.val, ha⟩ : Fin ℓ) = ⟨b.val, hb⟩
        · exact Fin.ext (by simpa using congrArg Fin.val hc)
        · have := congrFun hab ⟨a.val, ha⟩
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hc] at this
          exact absurd this (hval _)
      · exfalso
        simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
        obtain ⟨k, hk⟩ : ∃ k : Fin ℓ, k ≠ ⟨a.val, ha⟩ := by
          by_cases h0 : a.val = 0
          · exact ⟨⟨1, by omega⟩, by intro hc; have := congrArg Fin.val hc; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, by intro hc; have := congrArg Fin.val hc; simp at this; omega⟩
        have := congrFun hab k
        simp only [Pi.single_apply, hk, if_false] at this
        exact mul_ne_zero (h2pow _) (inv_ne_zero (hd k)) this.symm
      · exfalso
        simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
        obtain ⟨k, hk⟩ : ∃ k : Fin ℓ, k ≠ ⟨b.val, hb⟩ := by
          by_cases h0 : b.val = 0
          · exact ⟨⟨1, by omega⟩, by intro hc; have := congrArg Fin.val hc; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, by intro hc; have := congrArg Fin.val hc; simp at this; omega⟩
        have := congrFun hab k
        simp only [Pi.single_apply, hk, if_false] at this
        exact mul_ne_zero (h2pow _) (inv_ne_zero (hd k)) this
      · exact Fin.ext (by omega)
    · intro i
      simp only [out2]
      by_cases hi : i.val < ℓ
      · simp only [hi, dif_pos]
        rw [hsingle]
        split_ifs
        · field_simp
        · simp
      · simp only [hi, dif_neg, not_false_eq_true]
        set c0 : RVec p ℓ := fun j => h (Pi.single j 1) with hc0
        set c1 : RVec p ℓ := fun j => h (Pi.single j 2) * (2 : ZMod p)⁻¹ with hc1
        set ρs : RVec p ℓ := fun j => 2 ^ j.val * (c1 j - c0 j)⁻¹ with hρs
        set y : ZMod p := h ρs - ∑ j, 2 ^ j.val * c0 j * (c1 j - c0 j)⁻¹ with hy
        have hterm : ∀ j : Fin ℓ, ρs j * (if y.val.testBit j.val then c1 j else c0 j) =
            2 ^ j.val * c0 j * (c1 j - c0 j)⁻¹ +
              (((2 ^ j.val * (if y.val.testBit j.val then 1 else 0) : ℕ)) : ZMod p) := by
          intro j
          have hdj : c1 j - c0 j ≠ 0 := hd j
          simp only [hρs]
          split_ifs
          · push_cast; field_simp; ring
          · push_cast; ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
          ← Nat.cast_sum, Fin.sum_univ_eq_sum_range
            (fun j => 2 ^ j * (if y.val.testBit j then 1 else 0)) ℓ, digit_sum,
          Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt y) hℓ), ZMod.natCast_zmod_val, hy]
        ring

end

end CityOneMore.Sol

open CityOneMore CityOneMore.Sol in
theorem solution (p ℓ : ℕ) [Fact p.Prime] (hp : 2 < p) (hℓ : p ≤ 2 ^ ℓ)
    (h : RVec p ℓ → ZMod p) :
    rosValid h ((rosAttack p ℓ).count h).1.1 ((rosAttack p ℓ).count h).1.2 ∧
      ((rosAttack p ℓ).count h).2 ≤ 2 * ℓ + 1 :=
  ros_attack' p ℓ hp hℓ h
