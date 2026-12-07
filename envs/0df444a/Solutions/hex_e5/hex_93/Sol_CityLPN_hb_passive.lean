-- Prove2me | solution 1 for CityLPN.hb_passive
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:39:24.726275+00:00
-- url     : https://prove2.me/submissions/75f4a699-3d9d-4cc1-a1bd-bc5886b7d97e

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPNAux
open CityLPN

theorem prob_def {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [prob_def, Finset.sum_boole]

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical
  rw [prob_def]; positivity

theorem prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  rw [prob_def]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

theorem prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact h ω hω)

theorem prob_or_le {Ω : Type*} [Fintype Ω] {E F G : Ω → Prop} (h : ∀ ω, E ω → F ω ∨ G ω) :
    prob E ≤ prob F + prob G := by
  classical
  rw [prob_def, prob_def, prob_def, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (Finset.univ.filter E).card ≤ (Finset.univ.filter F ∪ Finset.univ.filter G).card :=
    Finset.card_le_card (fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      exact h ω hω)
  exact_mod_cast h1.trans (Finset.card_union_le _ _)

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {E : Ω → Prop}
    {E' : Ω' → Prop} (h : ∀ ω, E ω ↔ E' (e ω)) : prob E = prob E' :=
  (prob_congr h).trans (prob_equiv e E')

theorem prob_and_indep {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop) :
    prob (fun w : α × β => E w.1 ∧ F w.2) = prob E * prob F := by
  classical
  rw [prob_def, prob_def, prob_def]
  have : (Finset.univ.filter fun w : α × β => E w.1 ∧ F w.2) =
      (Finset.univ.filter E) ×ˢ (Finset.univ.filter F) := by
    ext ⟨a, b⟩; simp
  rw [this, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]

theorem prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_def]
  simp

theorem prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  have := prob_and_indep E (fun _ : β => True)
  rw [prob_true, mul_one] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (F : β → Prop) :
    prob (fun w : α × β => F w.2) = prob F := by
  have := prob_and_indep (fun _ : α => True) F
  rw [prob_true, one_mul] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd_le {α β : Type*} [Fintype α] [Fintype β] (F : β → Prop) :
    prob (fun w : α × β => F w.2) ≤ prob F := by
  have := prob_and_indep (fun _ : α => True) F
  have h2 : prob (fun w : α × β => F w.2) = prob (fun _ : α => True) * prob F := by
    rw [← this]; exact prob_congr (by simp)
  rw [h2]
  exact mul_le_of_le_one_left (prob_nonneg _) (prob_le_one _)

/-- If every slice has probability at most `p`, so does the whole event. -/
theorem prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (p : ℝ)
    (hp : 0 ≤ p) (h : ∀ a, prob (fun b => E (a, b)) ≤ p) : prob E ≤ p := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card β) with hβ | hβ
  · simp [hβ, hp]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hα | hα
  · simp [hα, hp]
  have hβ' : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  have hα' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  rw [div_le_iff₀ (by positivity)]
  have h' : ∀ a, (∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ p * Fintype.card β := by
    intro a
    have := h a
    rw [prob_eq_sum, div_le_iff₀ hβ'] at this
    exact this
  calc (∑ a, ∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ ∑ _a : α, p * Fintype.card β :=
        Finset.sum_le_sum (fun a _ => h' a)
    _ = p * (Fintype.card α * Fintype.card β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Characters of `ZMod 2` -/

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem zmod2_ne_zero (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem zmod2_neg (x : ZMod 2) : -x = x := by revert x; decide

theorem zmod2_sub (x y : ZMod 2) : x - y = x + y := by revert x y; decide

noncomputable def chi (x : ZMod 2) : ℝ := if x = 1 then -1 else 1

theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have h2 : ((1 : ZMod 2) + 1 = 1) = False := by simp
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [chi, h2]

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem ind_eq_chi (x : ZMod 2) : (if x = 1 then (1 : ℝ) else 0) = (1 - chi x) / 2 := by
  unfold chi; split_ifs <;> norm_num

/-- The bias `E[(-1)^X]` of a bit. -/
noncomputable def bias {Ω : Type*} [Fintype Ω] (X : Ω → ZMod 2) : ℝ :=
  (∑ ω, chi (X ω)) / (Fintype.card Ω : ℝ)

theorem prob_eq_bias {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    prob (fun ω => X ω = 1) = (1 - bias X) / 2 := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [prob_eq_sum, bias]
  simp_rw [ind_eq_chi]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

theorem bias_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    bias X = 1 - 2 * prob (fun ω => X ω = 1) := by
  rw [prob_eq_bias]; ring

theorem bias_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : ι → Type*) [∀ i, Fintype (Ω i)]
    (X : ∀ i, Ω i → ZMod 2) :
    bias (fun ω : ∀ i, Ω i => ∑ i, X i (ω i)) = ∏ i, bias (X i) := by
  unfold bias
  have hχ : ∀ ω : ∀ i, Ω i, chi (∑ i, X i (ω i)) = ∏ i, chi (X i (ω i)) :=
    fun ω => chi_sum _ _
  simp_rw [hχ]
  rw [Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

theorem bias_prod_add {α β : Type*} [Fintype α] [Fintype β] (X : α → ZMod 2) (Y : β → ZMod 2) :
    bias (fun w : α × β => X w.1 + Y w.2) = bias X * bias Y := by
  unfold bias
  simp_rw [chi_add]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm,
    Finset.sum_mul_sum]

theorem bias_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (X : Ω' → ZMod 2) :
    bias (fun ω => X (e ω)) = bias X := by
  unfold bias
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun ω' => chi (X ω'))]

theorem bias_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {X : Ω → ZMod 2}
    {X' : Ω' → ZMod 2} (h : ∀ ω, X ω = X' (e ω)) : bias X = bias X' := by
  have : X = fun ω => X' (e ω) := funext h
  rw [this, bias_equiv]

theorem bias_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (Y : β → ZMod 2) :
    bias (fun w : α × β => Y w.2) = bias Y := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold bias
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

/-! ### Noise -/

theorem bias_bit (N : Noise) : bias N.bit = 1 - 2 * N.rate := by
  rw [bias_eq]; rfl

theorem bias_bit_mul (N : Noise) :
    bias (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2) = 1 - 2 * N.rate ^ 2 := by
  rw [bias_eq]
  have : prob (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2 = 1) = N.rate * N.rate := by
    unfold Noise.rate
    rw [← prob_and_indep]
    apply prob_congr
    intro c
    generalize N.bit c.1 = x
    generalize N.bit c.2 = y
    revert x y; decide
  rw [this]; ring

end CityLPNAux

namespace CityLPNAux
open CityLPN

theorem rate_eq (N : Noise) :
    N.rate = ((Finset.univ.filter fun c : N.NC => N.bit c ≠ 0).card : ℝ) /
      (Fintype.card N.NC : ℝ) := by
  unfold Noise.rate
  rw [prob_def]
  congr 3
  ext c
  simp [zmod2_ne_zero]

theorem card_supp_eq (N : Noise) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (S : Finset ρ) :
    (Finset.univ.filter fun c : ρ → N.NC =>
        (Finset.univ.filter fun i => N.bit (c i) ≠ 0) = S).card =
      (Finset.univ.filter fun c : N.NC => N.bit c ≠ 0).card ^ S.card *
        (Finset.univ.filter fun c : N.NC => ¬ N.bit c ≠ 0).card ^ (Fintype.card ρ - S.card) := by
  classical
  have h1 : (Finset.univ.filter fun c : ρ → N.NC =>
        (Finset.univ.filter fun i => N.bit (c i) ≠ 0) = S) =
      Fintype.piFinset (fun i => if i ∈ S then Finset.univ.filter (fun c : N.NC => N.bit c ≠ 0)
        else Finset.univ.filter (fun c : N.NC => ¬ N.bit c ≠ 0)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · rw [if_pos hi]; simpa using (h i).2 hi
      · rw [if_neg hi]; simpa using fun h0 => hi ((h i).1 h0)
    · intro h i
      have := h i
      by_cases hi : i ∈ S
      · rw [if_pos hi] at this; simpa [hi] using this
      · rw [if_neg hi] at this; simpa [hi] using this
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ i : ρ, (if i ∈ S then Finset.univ.filter (fun c : N.NC => N.bit c ≠ 0)
        else Finset.univ.filter (fun c : N.NC => ¬ N.bit c ≠ 0)).card =
      if i ∈ S then (Finset.univ.filter (fun c : N.NC => N.bit c ≠ 0)).card
        else (Finset.univ.filter (fun c : N.NC => ¬ N.bit c ≠ 0)).card := fun i => by
    split_ifs <;> rfl
  simp_rw [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h3 : (Finset.univ.filter fun i => i ∈ S) = S := by ext; simp
  have h4 : (Finset.univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
  rw [h3, h4, Finset.card_compl]

/-- Distribution of the weight of a vector of i.i.d. noise bits. -/
theorem prob_wt (N : Noise) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (P : ℕ → Prop)
    [DecidablePred P] :
    prob (fun c : ρ → N.NC => P (wt (N.vec c))) =
      ∑ w ∈ (Finset.range (Fintype.card ρ + 1)).filter P,
        ((Fintype.card ρ).choose w : ℝ) * N.rate ^ w * (1 - N.rate) ^ (Fintype.card ρ - w) := by
  classical
  have hAB : (Finset.univ.filter fun c : N.NC => N.bit c ≠ 0).card +
      (Finset.univ.filter fun c : N.NC => ¬ N.bit c ≠ 0).card = Fintype.card N.NC := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hτ := rate_eq N
  generalize hA : (Finset.univ.filter fun c : N.NC => N.bit c ≠ 0).card = a at hAB hτ
  generalize hB : (Finset.univ.filter fun c : N.NC => ¬ N.bit c ≠ 0).card = b at hAB
  have hd : (0 : ℝ) < Fintype.card N.NC := by exact_mod_cast Fintype.card_pos
  have hτ' : 1 - N.rate = (b : ℝ) / (Fintype.card N.NC : ℝ) := by
    rw [hτ, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne', ← hAB]; push_cast; ring
  have hcount : (Finset.univ.filter fun c : ρ → N.NC => P (wt (N.vec c))).card =
      ∑ S ∈ (Finset.univ : Finset ρ).powerset,
        (fun w => if P w then a ^ w * b ^ (Fintype.card ρ - w) else 0) S.card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun c : ρ → N.NC => Finset.univ.filter fun i => N.bit (c i) ≠ 0)
      (t := Finset.univ.powerset) (fun c _ => by simp)]
    apply Finset.sum_congr rfl
    intro S _
    have hw : ∀ c : ρ → N.NC, (Finset.univ.filter fun i => N.bit (c i) ≠ 0) = S →
        wt (N.vec c) = S.card := by
      intro c h; rw [← h]; rfl
    by_cases hP : P S.card
    · simp only [if_pos hP]
      rw [← hA, ← hB, ← card_supp_eq N S]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [hw c h]; exact hP, h⟩
    · simp only [if_neg hP]
      apply Finset.card_eq_zero.mpr
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro h1 h2
      apply hP; rw [← hw c h2]; exact h1
  rw [prob_def, hcount,
    Finset.sum_powerset_apply_card (fun w => if P w then a ^ w * b ^ (Fintype.card ρ - w) else 0),
    Finset.card_univ, Fintype.card_fun, Finset.sum_filter]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w hw
  have hwk : w ≤ Fintype.card ρ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  by_cases hP : P w
  · simp only [if_pos hP]
    rw [hτ', hτ, div_pow, div_pow, smul_eq_mul]
    push_cast
    have : (Fintype.card N.NC : ℝ) ^ Fintype.card ρ =
        (Fintype.card N.NC : ℝ) ^ w * (Fintype.card N.NC : ℝ) ^ (Fintype.card ρ - w) := by
      rw [← pow_add, Nat.add_sub_cancel' hwk]
    rw [this]
    field_simp
  · simp [hP]

theorem rate_nonneg (N : Noise) : 0 ≤ N.rate := prob_nonneg _
theorem rate_le_one (N : Noise) : N.rate ≤ 1 := prob_le_one _

theorem binTail_eq (N : Noise) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (t : ℕ) :
    prob (fun c : ρ → N.NC => ¬ wt (N.vec c) ≤ t) = binTail (Fintype.card ρ) N.rate t := by
  have := prob_wt N (ρ := ρ) (fun w => t < w)
  unfold binTail
  rw [← this]
  exact prob_congr (fun c => not_le)

end CityLPNAux

namespace CityLPNAux
open CityLPN Matrix

theorem wt_sub_add_le {ρ : Type} [Fintype ρ] (a b c : ρ → ZMod 2) :
    wt (a - (b + c)) ≤ wt (a - b) + wt c := by
  classical
  unfold wt
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.sub_apply,
    Pi.add_apply] at hi ⊢
  by_contra hcon
  push Not at hcon
  apply hi
  have h1 : a i = b i := sub_eq_zero.mp hcon.1
  rw [h1, hcon.2]; simp

/-- `(Option Q × ρ → X) ≃ (Q → ρ → X) × (ρ → X)`. -/
def optSplit (Q ρ X : Type) : (Option Q × ρ → X) ≃ (Q → ρ → X) × (ρ → X) where
  toFun g := (fun i r => g (some i, r), fun r => g (none, r))
  invFun p := fun x => Option.elim x.1 (p.2 x.2) (fun i => p.1 i x.2)
  left_inv g := by
    funext ⟨o, r⟩; cases o <;> rfl
  right_inv _ := rfl

def splitM (Q ρ κ : Type) :
    Matrix (Option Q × ρ) κ (ZMod 2) ≃ (Q → Matrix ρ κ (ZMod 2)) × Matrix ρ κ (ZMod 2) where
  toFun M := (fun i r j => M (some i, r) j, fun r j => M (none, r) j)
  invFun p := fun x j => Option.elim x.1 (p.2 x.2 j) (fun i => p.1 i x.2 j)
  left_inv M := by
    funext ⟨o, r⟩ j; cases o <;> rfl
  right_inv _ := rfl

def eR (W C Q ρ κ : Type) :
    (W × Matrix (Option Q × ρ) κ (ZMod 2) × (κ → ZMod 2) × (Option Q × ρ → C)) ≃
      ((W × (κ → ZMod 2) × (Q → Matrix ρ κ (ZMod 2) × (ρ → C)) × Matrix ρ κ (ZMod 2)) ×
        (ρ → C)) where
  toFun w := ((w.1, w.2.2.1,
      (fun i => ((splitM Q ρ κ w.2.1).1 i, (optSplit Q ρ C w.2.2.2).1 i)),
      (splitM Q ρ κ w.2.1).2), (optSplit Q ρ C w.2.2.2).2)
  invFun p := (p.1.1, (splitM Q ρ κ).symm (fun i => (p.1.2.2.1 i).1, p.1.2.2.2), p.1.2.1,
      (optSplit Q ρ C).symm (fun i => (p.1.2.2.1 i).2, p.2))
  left_inv w := by
    obtain ⟨ω, M, s, e⟩ := w
    simp
  right_inv p := by
    obtain ⟨⟨ω, s, T, C⟩, ν⟩ := p
    simp

def eU (W Q ρ κ : Type) :
    (W × Matrix (Option Q × ρ) κ (ZMod 2) × (Option Q × ρ → ZMod 2)) ≃
      ((W × Matrix (Option Q × ρ) κ (ZMod 2) × (Q → ρ → ZMod 2)) × (ρ → ZMod 2)) where
  toFun w := ((w.1, w.2.1, (optSplit Q ρ (ZMod 2) w.2.2).1), (optSplit Q ρ (ZMod 2) w.2.2).2)
  invFun p := (p.1.1, p.1.2.1, (optSplit Q ρ (ZMod 2)).symm (p.1.2.2, p.2))
  left_inv w := by
    obtain ⟨ω, M, y⟩ := w
    simp
  right_inv p := by
    obtain ⟨⟨ω, M, Y⟩, y⟩ := p
    simp

/-- The uniform bit as a noise sampler. -/
def unifNoise : Noise where
  NC := ZMod 2
  bit c := c

theorem unifNoise_rate : unifNoise.rate = 1 / 2 := by
  unfold Noise.rate
  rw [prob_def]
  have h1 : (Finset.univ.filter fun c : unifNoise.NC => unifNoise.bit c = 1).card = 1 := by
    decide
  have h2 : Fintype.card unifNoise.NC = 2 := by decide
  rw [h1, h2]; norm_num

theorem ball_le {ρ : Type} [Fintype ρ] [DecidableEq ρ] (u : ℕ) :
    prob (fun y : ρ → ZMod 2 => wt y ≤ u) ≤
      (1 / 2 : ℝ) ^ Fintype.card ρ *
        ∑ i ∈ Finset.range (u + 1), ((Fintype.card ρ).choose i : ℝ) := by
  have h := prob_wt unifNoise (ρ := ρ) (fun w => w ≤ u)
  have h' : prob (fun y : ρ → ZMod 2 => wt y ≤ u) =
      prob (fun c : ρ → unifNoise.NC => wt (unifNoise.vec c) ≤ u) := rfl
  rw [h', h, unifNoise_rate, Finset.mul_sum]
  have hsub : (Finset.range (Fintype.card ρ + 1)).filter (fun w => w ≤ u) ⊆
      Finset.range (u + 1) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hw.2)
  calc ∑ w ∈ (Finset.range (Fintype.card ρ + 1)).filter (fun w => w ≤ u),
        ((Fintype.card ρ).choose w : ℝ) * (1 / 2) ^ w * (1 - 1 / 2) ^ (Fintype.card ρ - w)
      = ∑ w ∈ (Finset.range (Fintype.card ρ + 1)).filter (fun w => w ≤ u),
        (1 / 2 : ℝ) ^ Fintype.card ρ * ((Fintype.card ρ).choose w : ℝ) := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [Finset.mem_filter, Finset.mem_range] at hw
        have hwk : w ≤ Fintype.card ρ := Nat.lt_succ_iff.mp hw.1
        have e : (1 / 2 : ℝ) ^ Fintype.card ρ = (1 / 2) ^ w * (1 / 2) ^ (Fintype.card ρ - w) := by
          rw [← pow_add, Nat.add_sub_cancel' hwk]
        rw [e]; norm_num; ring
    _ ≤ ∑ w ∈ Finset.range (u + 1), (1 / 2 : ℝ) ^ Fintype.card ρ *
        ((Fintype.card ρ).choose w : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        positivity

section
variable {Q ρ κ : Type} [Fintype Q] [Fintype ρ] [Fintype κ] [DecidableEq Q] [DecidableEq ρ]
  [DecidableEq κ]

noncomputable def PR (N : Noise) (A : HBAdv Q ρ κ) (u : ℕ) : ℝ :=
  prob (fun w : A.Ω × Matrix (Option Q × ρ) κ (ZMod 2) × (κ → ZMod 2) ×
      (Option Q × ρ → N.NC) =>
    (hbRed A u).run w.1 w.2.1 (w.2.1 *ᵥ w.2.2.1 + N.vec w.2.2.2) = true)

noncomputable def PU (A : HBAdv Q ρ κ) (u : ℕ) : ℝ :=
  prob (fun w : A.Ω × Matrix (Option Q × ρ) κ (ZMod 2) × (Option Q × ρ → ZMod 2) =>
    (hbRed A u).run w.1 w.2.1 w.2.2 = true)

theorem advLPN_hbRed (N : Noise) (A : HBAdv Q ρ κ) (u : ℕ) :
    advLPN N (hbRed A u) = |PR N A u - PU A u| := rfl

theorem PR_eq (N : Noise) (A : HBAdv Q ρ κ) (u : ℕ) :
    PR N A u = prob (fun p : (A.Ω × (κ → ZMod 2) × (Q → Matrix ρ κ (ZMod 2) × (ρ → N.NC)) ×
        Matrix ρ κ (ZMod 2)) × (ρ → N.NC) =>
      wt (A.run p.1.1 (fun i => ((p.1.2.2.1 i).1,
          (p.1.2.2.1 i).1 *ᵥ p.1.2.1 + N.vec (p.1.2.2.1 i).2)) p.1.2.2.2 -
        (p.1.2.2.2 *ᵥ p.1.2.1 + N.vec p.2)) ≤ u) :=
  prob_of_equiv (eR A.Ω N.NC Q ρ κ) (fun _ => decide_eq_true_iff)

theorem PU_eq (A : HBAdv Q ρ κ) (u : ℕ) :
    PU A u = prob (fun p : (A.Ω × Matrix (Option Q × ρ) κ (ZMod 2) × (Q → ρ → ZMod 2)) ×
        (ρ → ZMod 2) =>
      wt (A.run p.1.1 (fun i => (fun r j => p.1.2.1 (some i, r) j, p.1.2.2 i))
          (fun r j => p.1.2.1 (none, r) j) - p.2) ≤ u) :=
  prob_of_equiv (eU A.Ω Q ρ κ) (fun _ => decide_eq_true_iff)

theorem PU_le (A : HBAdv Q ρ κ) (u : ℕ) :
    PU A u ≤ (1 / 2 : ℝ) ^ Fintype.card ρ *
        ∑ i ∈ Finset.range (u + 1), ((Fintype.card ρ).choose i : ℝ) := by
  rw [PU_eq]
  apply prob_prod_le
  · positivity
  · intro a
    have h := prob_equiv (Equiv.subLeft (A.run a.1 (fun i => (fun r j => a.2.1 (some i, r) j,
      a.2.2 i)) (fun r j => a.2.1 (none, r) j))) (fun y : ρ → ZMod 2 => wt y ≤ u)
    exact (le_of_eq h).trans (ball_le u)

theorem hbWin_le (N : Noise) (A : HBAdv Q ρ κ) (t t' : ℕ) :
    hbWin N t A ≤ PR N A (t + t') + binTail (Fintype.card ρ) N.rate t' := by
  have h1 : hbWin N t A = prob (fun p : (A.Ω × (κ → ZMod 2) ×
      (Q → Matrix ρ κ (ZMod 2) × (ρ → N.NC)) × Matrix ρ κ (ZMod 2)) × (ρ → N.NC) =>
      hbVerify p.1.2.1 t p.1.2.2.2
        (A.run p.1.1 (fun i => ((p.1.2.2.1 i).1,
          (p.1.2.2.1 i).1 *ᵥ p.1.2.1 + N.vec (p.1.2.2.1 i).2)) p.1.2.2.2)) :=
    (prob_fst (β := ρ → N.NC) _).symm
  have h2 := prob_snd_le (α := A.Ω × (κ → ZMod 2) ×
      (Q → Matrix ρ κ (ZMod 2) × (ρ → N.NC)) × Matrix ρ κ (ZMod 2))
    (fun c : ρ → N.NC => ¬ wt (N.vec c) ≤ t')
  rw [binTail_eq] at h2
  rw [h1, PR_eq]
  refine (prob_or_le (G := fun p => ¬ wt (N.vec p.2) ≤ t') ?_).trans (by linarith)
  rintro ⟨⟨ω, s, T, C⟩, ν⟩ hH
  by_cases hν : wt (N.vec ν) ≤ t'
  · left
    unfold hbVerify at hH
    exact (wt_sub_add_le _ _ _).trans (Nat.add_le_add hH hν)
  · right; exact hν

end

end CityLPNAux

open CityLPN CityLPNAux in
theorem solution (N : Noise) {Q ρ κ : Type} [Fintype Q] [Fintype ρ] [Fintype κ]
    [DecidableEq Q] [DecidableEq ρ] [DecidableEq κ] (A : HBAdv Q ρ κ) (t t' : ℕ) :
    hbWin N t A ≤ advLPN N (hbRed A (t + t')) +
      (1 / 2 : ℝ) ^ Fintype.card ρ *
        ∑ i ∈ Finset.range (t + t' + 1), ((Fintype.card ρ).choose i : ℝ) +
      binTail (Fintype.card ρ) N.rate t' := by
  have h1 := hbWin_le N A t t'
  have h2 := PU_le A (t + t')
  have h3 := le_abs_self (PR N A (t + t') - PU A (t + t'))
  rw [advLPN_hbRed]
  linarith
