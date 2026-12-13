-- Prove2me | solution 1 for Davidiuk2026Chores.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T19:07:51.786106+00:00
-- url     : https://prove2.me/submissions/31a4ba6d-1090-483c-be35-af07e4468b92

import Mathlib
import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Davidiuk2026Chores


/-! ### Proposition 3.1: threshold-proper allocations are Pareto-optimal -/

theorem sum_cast_eq {n : ℕ} (a : Fin n → ℕ) (m : ℕ) (h : ∑ i, a i = m) :
    ∑ i, (a i : ℝ) = m := by
  rw [← h]; push_cast; rfl

theorem proposition_3_1 (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (a b : Fin n → ℕ) (hc : IsCompleteAlloc mA mB a b) (t : Fin n) (hp : IsThresholdProper r a b t) :
    IsPO mA mB (fun _ => 1) r a b := by
  rintro ⟨a', b', hc', hweak, i0, hstrict⟩
  simp only [cost, one_mul] at hweak hstrict
  set ρ := r t with hρ
  have hρpos : 0 < ρ := hr t
  -- each agent's change, at the common coefficients `(1, ρ)`, is nonpositive
  have key : ∀ i, ((a' i : ℝ) + ρ * b' i) - ((a i : ℝ) + ρ * b i) ≤
      (if r i ≤ ρ then 1 else ρ / r i) *
        (((a' i : ℝ) + r i * b' i) - ((a i : ℝ) + r i * b i)) := by
    intro i
    rcases lt_trichotomy i t with hit | hit | hit
    · have hri : r i ≤ ρ := hmono hit.le
      have hb : (b' i : ℝ) ≤ b i := by
        by_contra hcon
        push Not at hcon
        have h1 : (b i : ℝ) + 1 ≤ b' i := by
          have : b i + 1 ≤ b' i := by exact_mod_cast hcon
          exact_mod_cast this
        have h2 := hweak i
        have h3 := hp.1 i hit
        have h4 : (0 : ℝ) ≤ a' i := by positivity
        nlinarith [hr i]
      rw [if_pos hri, one_mul]
      nlinarith
    · subst hit
      rw [if_pos le_rfl, one_mul]
    · have hri : ρ ≤ r i := hmono hit.le
      have ha : (a' i : ℝ) ≤ a i := by
        by_contra hcon
        push Not at hcon
        have h1 : (a i : ℝ) + 1 ≤ a' i := by
          have : a i + 1 ≤ a' i := by exact_mod_cast hcon
          exact_mod_cast this
        have h2 := hweak i
        have h3 := hp.2 i hit
        have h4 : (0 : ℝ) ≤ r i * b' i := by have := hr i; positivity
        nlinarith
      by_cases hle : r i ≤ ρ
      · have : r i = ρ := le_antisymm hle hri
        rw [if_pos hle, one_mul, this]
      · rw [if_neg hle]
        have hri0 := hr i
        rw [div_mul_eq_mul_div, le_div_iff₀ hri0]
        nlinarith
  have hcoef : ∀ i, 0 < (if r i ≤ ρ then (1 : ℝ) else ρ / r i) := by
    intro i; split_ifs
    · exact one_pos
    · exact div_pos hρpos (hr i)
  have hle : ∀ i ∈ univ, ((a' i : ℝ) + ρ * b' i) - ((a i : ℝ) + ρ * b i) ≤ 0 := by
    intro i _
    refine (key i).trans ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hcoef i).le (by linarith [hweak i])
  have hlt : ((a' i0 : ℝ) + ρ * b' i0) - ((a i0 : ℝ) + ρ * b i0) < 0 :=
    (key i0).trans_lt (mul_neg_of_pos_of_neg (hcoef i0) (by linarith [hstrict]))
  have hsum := Finset.sum_lt_sum hle ⟨i0, mem_univ _, hlt⟩
  simp only [sum_const_zero, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [sum_cast_eq a' mA hc'.1, sum_cast_eq b' mB hc'.2, sum_cast_eq a mA hc.1,
    sum_cast_eq b mB hc.2] at hsum
  linarith

/-! ### Invariances: swapping types, rescaling, relabelling -/

theorem swap_types (n mA mB : ℕ) (α β : Fin n → ℝ) (a b : Fin n → ℕ) :
    (IsEFX β α b a ↔ IsEFX α β a b) ∧ (IsPO mB mA β α b a ↔ IsPO mA mB α β a b) := by
  have hc : ∀ (x y : Fin n → ℕ) i j, cost β α i (x j) (y j) = cost α β i (y j) (x j) := by
    intro x y i j; simp only [cost]; ring
  constructor
  · simp only [IsEFX, hc]
    exact forall_congr' fun i => forall_congr' fun j => and_comm
  · simp only [IsPO, ParetoDominates, IsCompleteAlloc, hc]
    constructor
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, h4⟩; exact h ⟨b', a', ⟨h2, h1⟩, h3, h4⟩
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, h4⟩; exact h ⟨b', a', ⟨h2, h1⟩, h3, h4⟩

theorem scale_invariance (n mA mB : ℕ) (α β c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (a b : Fin n → ℕ) :
    (IsEFX (fun i => c i * α i) (fun i => c i * β i) a b ↔ IsEFX α β a b) ∧
    (IsPO mA mB (fun i => c i * α i) (fun i => c i * β i) a b ↔ IsPO mA mB α β a b) := by
  have hcost : ∀ i x y, cost (fun i => c i * α i) (fun i => c i * β i) i x y =
      c i * cost α β i x y := by
    intro i x y; simp only [cost]; ring
  constructor
  · simp only [IsEFX, hcost]
    refine forall_congr' fun i => forall_congr' fun j => and_congr ?_ ?_
    · refine imp_congr_right fun _ => ?_
      rw [← mul_sub, mul_le_mul_iff_right₀ (hc i)]
    · refine imp_congr_right fun _ => ?_
      rw [← mul_sub, mul_le_mul_iff_right₀ (hc i)]
  · simp only [IsPO, ParetoDominates, hcost, mul_le_mul_iff_right₀ (hc _),
      mul_lt_mul_iff_right₀ (hc _)]

theorem perm_invariance (n mA mB : ℕ) (σ : Equiv.Perm (Fin n)) (α β : Fin n → ℝ)
    (a b : Fin n → ℕ) :
    (IsEFX (α ∘ σ) (β ∘ σ) (a ∘ σ) (b ∘ σ) ↔ IsEFX α β a b) ∧
    (IsPO mA mB (α ∘ σ) (β ∘ σ) (a ∘ σ) (b ∘ σ) ↔ IsPO mA mB α β a b) := by
  constructor
  · simp only [IsEFX, cost, Function.comp]
    constructor
    · intro h i j
      simpa using h (σ.symm i) (σ.symm j)
    · intro h i j; exact h (σ i) (σ j)
  · simp only [IsPO, ParetoDominates, IsCompleteAlloc, cost, Function.comp]
    constructor
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, i, h4⟩
      refine h ⟨a' ∘ σ, b' ∘ σ, ⟨?_, ?_⟩, fun j => h3 (σ j), σ.symm i, by simpa using h4⟩
      · rw [← h1]; exact Equiv.sum_comp σ a'
      · rw [← h2]; exact Equiv.sum_comp σ b'
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, i, h4⟩
      refine h ⟨a' ∘ σ.symm, b' ∘ σ.symm, ⟨?_, ?_⟩, fun j => by simpa using h3 (σ.symm j),
        σ i, by simpa using h4⟩
      · rw [← h1]; exact Equiv.sum_comp σ.symm a'
      · rw [← h2]; exact Equiv.sum_comp σ.symm b'

/-! ### Trivial cases (Section 2) -/

theorem one_agent (mA mB : ℕ) (α β : Fin 1 → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    IsCompleteAlloc mA mB (fun _ : Fin 1 => mA) (fun _ => mB) ∧
      IsEFX α β (fun _ => mA) (fun _ => mB) ∧
      IsPO mA mB α β (fun _ => mA) (fun _ => mB) := by
  refine ⟨⟨by simp, by simp⟩, fun i j => ?_, ?_⟩
  · have : i = j := Subsingleton.elim i j
    subst this
    constructor <;> intro _ <;> simp only [cost] <;> linarith [hα i, hβ i]
  · rintro ⟨a', b', ⟨h1, h2⟩, h3, i, h4⟩
    have e1 : a' i = mA := by simpa [Subsingleton.elim i 0] using h1
    have e2 : b' i = mB := by simpa [Subsingleton.elim i 0] using h2
    rw [e1, e2] at h4
    exact lt_irrefl _ h4

theorem one_type_po (n mA : ℕ) (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (a b : Fin n → ℕ)
    (hc : IsCompleteAlloc mA 0 a b) : IsPO mA 0 α β a b := by
  rintro ⟨a', b', ⟨h1, h2⟩, h3, i0, h4⟩
  have hb : ∀ i, b i = 0 := fun i => by
    have := hc.2; rw [sum_eq_zero_iff] at this; exact this i (mem_univ i)
  have hb' : ∀ i, b' i = 0 := fun i => by
    rw [sum_eq_zero_iff] at h2; exact h2 i (mem_univ i)
  simp only [cost, hb, hb', Nat.cast_zero, mul_zero, add_zero] at h3 h4
  have hle : ∀ i ∈ univ, a' i ≤ a i := fun i _ => by
    have := h3 i
    have h := (mul_le_mul_iff_right₀ (hα i)).mp this
    exact_mod_cast h
  have hlt : a' i0 < a i0 := by
    have h := (mul_lt_mul_iff_right₀ (hα i0)).mp h4
    exact_mod_cast h
  have := Finset.sum_lt_sum hle ⟨i0, mem_univ _, hlt⟩
  rw [h1, hc.1] at this
  exact lt_irrefl _ this

theorem one_type_efx (n : ℕ) (α β : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (a : Fin n → ℕ)
    (hbal : ∀ i j, a i ≤ a j + 1) : IsEFX α β a (fun _ => 0) := by
  intro i j
  refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
  simp only [cost, Nat.cast_zero, mul_zero, add_zero]
  have h : (a i : ℝ) ≤ a j + 1 := by exact_mod_cast hbal i j
  nlinarith [hα i]

/-! ### Choosing the orientation (Section 6.3) -/

theorem orientation (n mA mB : ℕ) (hn : 1 ≤ n) (r : Fin n → ℝ) :
    (1 ≤ n - (univ.filter fun i => r i < 1).card ∧
      mA * (univ.filter fun i => r i < 1).card ≤ mB * (n - (univ.filter fun i => r i < 1).card)) ∨
    (1 ≤ n - (univ.filter fun i => 1 < r i).card ∧
      mB * (univ.filter fun i => 1 < r i).card ≤ mA * (n - (univ.filter fun i => 1 < r i).card)) := by
  set L := (univ.filter fun i => r i < 1).card with hL
  set G := (univ.filter fun i => 1 < r i).card with hG
  have hLG : L + G ≤ n := by
    rw [hL, hG, ← card_union_of_disjoint]
    · simpa using card_le_univ ((univ.filter fun i => r i < 1) ∪ (univ.filter fun i => 1 < r i))
    · rw [disjoint_filter]; intro i _ h1 h2; linarith
  by_cases hH : 1 ≤ n - L
  · by_cases h2 : mA * L ≤ mB * (n - L)
    · exact Or.inl ⟨hH, h2⟩
    · right
      push Not at h2
      have hG1 : 1 ≤ n - G := by
        by_contra hcon
        have hL0 : L = 0 := by omega
        rw [hL0, mul_zero] at h2
        exact absurd h2 (Nat.not_lt_zero _)
      refine ⟨hG1, ?_⟩
      have e1 : mB * G ≤ mB * (n - L) := Nat.mul_le_mul_left _ (by omega)
      have e2 : mA * L ≤ mA * (n - G) := Nat.mul_le_mul_left _ (by omega)
      exact e1.trans (h2.le.trans e2)
  · right
    have hL' : L = n := by omega
    have hG0 : G = 0 := by omega
    rw [hG0]
    simp
    omega

/-! ### Table 1 -/

theorem table_1 :
    IsEFX (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![0, 0, 3] ![2, 1, 0] ∧
    IsEFX (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![1, 1, 1] ![1, 1, 1] ∧
    ParetoDominates 3 3 (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![0, 0, 3] ![2, 1, 0] ![1, 1, 1] ![1, 1, 1] ∧
    ¬ IsPO 3 3 (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![1, 1, 1] ![1, 1, 1] ∧
    IsPO 3 3 (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![0, 0, 3] ![2, 1, 0] := by
  have hdom : ParetoDominates 3 3 (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![0, 0, 3] ![2, 1, 0]
      ![1, 1, 1] ![1, 1, 1] := by
    refine ⟨⟨by decide, by decide⟩, fun i => ?_, ⟨0, ?_⟩⟩
    · fin_cases i <;> norm_num [cost]
    · norm_num [cost]
  refine ⟨fun i j => ?_, fun i j => ?_, hdom, fun h => h ⟨_, _, hdom⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cost]
  · fin_cases i <;> fin_cases j <;> norm_num [cost]
  · -- normalize by `α i = 2` and apply Proposition 3.1 with pivot `2` (the third agent)
    have hs := (scale_invariance 3 3 3 (fun _ => 1) ![1 / 2, 2, 3] (fun _ => 2)
      (fun _ => by norm_num) ![0, 0, 3] ![2, 1, 0]).2
    have e1 : (fun i : Fin 3 => (fun _ : Fin 3 => (2 : ℝ)) i * (fun _ : Fin 3 => (1 : ℝ)) i) =
        ![2, 2, 2] := by
      funext i; fin_cases i <;> simp
    have e2 : (fun i : Fin 3 => (fun _ : Fin 3 => (2 : ℝ)) i * (![1 / 2, 2, 3] : Fin 3 → ℝ) i) =
        ![1, 4, 6] := by
      funext i; fin_cases i <;> simp <;> norm_num
    rw [e1, e2] at hs
    rw [hs]
    refine proposition_3_1 3 3 3 ![1 / 2, 2, 3] (fun i => by fin_cases i <;> simp)
      ?_ _ _ ⟨by decide, by decide⟩ 2 ⟨fun i hi => ?_, fun j hj => ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
    · fin_cases i <;> simp at hi ⊢
    · fin_cases j <;> simp_all [Fin.lt_def]

/-! ### Lemma 7.1: the small-load certificate for one good type and one chore type -/

theorem lemma_7_1 (n mA mB : ℕ) (lam : Fin (n + 1) → ℝ) (hl : ∀ i, 0 < lam i)
    (hmin : ∀ i, lam 0 ≤ lam i) (a b : Fin (n + 1) → ℕ) (hc : IsCompleteAlloc mA mB a b)
    (hs : ∀ i, i ≠ 0 → lam i * b i < 1) :
    IsPOMixed mA mB (fun _ => 1) lam a b := by
  rintro ⟨a', b', hc', hweak, j0, hstrict⟩
  simp only [one_mul] at hweak hstrict
  have hl0 := hl 0
  -- each agent's term `Δa_i - λ_0 Δb_i` is nonnegative, and positive for a strict improvement
  have key : ∀ i, (a i - lam i * b i ≤ (a' i : ℝ) - lam i * b' i →
        0 ≤ ((a' i : ℝ) - a i) - lam 0 * ((b' i : ℝ) - b i)) ∧
      (a i - lam i * b i < (a' i : ℝ) - lam i * b' i →
        0 < ((a' i : ℝ) - a i) - lam 0 * ((b' i : ℝ) - b i)) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      constructor <;> intro h <;> linarith
    · have hli := hl i
      have hmi := hmin i
      have hsi := hs i hi
      have hb0 : (0 : ℝ) ≤ b' i := by positivity
      have hb1 : (0 : ℝ) ≤ b i := by positivity
      -- a weakly improving agent `i ≠ 0` cannot lose a good
      have hga : ∀ (_ : a i - lam i * b i ≤ (a' i : ℝ) - lam i * b' i), (a i : ℝ) ≤ a' i := by
        intro h
        by_contra hcon
        push Not at hcon
        have h1 : (a' i : ℝ) + 1 ≤ a i := by
          have : a' i + 1 ≤ a i := by exact_mod_cast hcon
          exact_mod_cast this
        nlinarith
      constructor
      · intro h
        have ha := hga h
        rcases le_or_gt (b i : ℝ) (b' i) with hb | hb
        · nlinarith
        · nlinarith
      · intro h
        have ha := hga h.le
        rcases le_or_gt (b i : ℝ) (b' i) with hb | hb
        · nlinarith
        · nlinarith
  have hsum := Finset.sum_lt_sum (fun i _ => (key i).1 (hweak i))
    ⟨j0, mem_univ _, (key j0).2 hstrict⟩
  simp only [sum_const_zero, sum_sub_distrib, ← mul_sum] at hsum
  rw [sum_cast_eq a' mA hc'.1, sum_cast_eq b' mB hc'.2, sum_cast_eq a mA hc.1,
    sum_cast_eq b mB hc.2] at hsum
  linarith

/-! ### Water filling, property (3) -/

theorem wfStep_spec {n : ℕ} (ρ : ℝ) (b : Fin n → ℕ) (a : Fin n → ℕ) (h : (univ : Finset (Fin n)).Nonempty) :
    ∃ k, (∀ j, (a k : ℝ) + ρ * b k ≤ a j + ρ * b j) ∧
      wfStep ρ b a = Function.update a k (a k + 1) := by
  unfold wfStep
  rw [dif_pos h]
  refine ⟨_, fun j => ?_, rfl⟩
  have hmem := max'_mem (univ.filter fun i => (a i : ℝ) + ρ * b i =
      univ.inf' h (fun j => (a j : ℝ) + ρ * b j)) (by
        obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' h (fun j => (a j : ℝ) + ρ * b j)
        exact ⟨i, by simp [hi]⟩)
  rw [mem_filter] at hmem
  rw [hmem.2]
  exact inf'_le _ (mem_univ j)

theorem wf_eq3 (n : ℕ) (ρ : ℝ) (b : Fin n → ℕ) (s : ℕ) (i : Fin n) (hi : 0 < wf ρ b s i)
    (j : Fin n) : (wf ρ b s i : ℝ) - 1 + ρ * b i ≤ wf ρ b s j + ρ * b j := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  induction s generalizing i j with
  | zero => simp [wf] at hi
  | succ s ih =>
    obtain ⟨k, hk, hstep⟩ := wfStep_spec ρ b (wf ρ b s) hne
    have hw : wf ρ b (s + 1) = Function.update (wf ρ b s) k (wf ρ b s k + 1) := hstep
    have hge : ∀ l, (wf ρ b s l : ℝ) ≤ wf ρ b (s + 1) l := by
      intro l
      rw [hw]
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; push_cast; linarith
      · rw [Function.update_of_ne hl]
    by_cases hik : i = k
    · subst hik
      have e1 := hge j
      have e2 := hk j
      rw [hw] at e1 ⊢
      rw [Function.update_self]
      push_cast
      linarith
    · have hi' : 0 < wf ρ b s i := by
        rw [hw, Function.update_of_ne hik] at hi; exact hi
      have h1 := ih i hi' j
      have h2 := hge j
      rw [hw, Function.update_of_ne hik]
      rw [hw] at h2
      linarith

/-! ### Lemma 4.1: agents holding type `A` satisfy EFX -/

theorem lemma_4_1_arch (n mA : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (b : Fin n → ℕ) (t : Fin n) (ht : 1 ≤ r t) (hbt : ∀ j, t < j → b j = 0)
    (hp : IsThresholdProper r (wf (r t) b mA) b t) (i : Fin n) (hi : 1 ≤ wf (r t) b mA i)
    (j : Fin n) :
    (cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - 1 ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) ∧
    (1 ≤ b i → cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - r i ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) := by
  have hri0 : 0 < r i := hr i
  set a := wf (r t) b mA with ha
  set ρ := r t with hρ
  have h3 := wf_eq3 n ρ b mA i hi j
  rw [← ha] at h3
  have hai : (1 : ℝ) ≤ a i := by exact_mod_cast hi
  have hbj : (0 : ℝ) ≤ b j := by positivity
  have haj : (0 : ℝ) ≤ a j := by positivity
  simp only [cost, one_mul]
  rcases lt_trichotomy i t with hit | hit | hit
  · have hri : r i ≤ ρ := hmono hit.le
    have hpi := hp.1 i hit
    have g1 : (a i : ℝ) + r i * b i - 1 ≤ a j + r i * b j := by
      rcases le_or_gt (b j) (b i) with hb | hb
      · have hb' : (b j : ℝ) ≤ b i := by exact_mod_cast hb
        nlinarith [mul_nonneg (sub_nonneg.mpr hri) (sub_nonneg.mpr hb')]
      · have hb' : (b i : ℝ) + 1 ≤ b j := by
          have : b i + 1 ≤ b j := hb
          exact_mod_cast this
        nlinarith [hri0]
    exact ⟨g1, fun _ => by linarith⟩
  · subst hit
    exact ⟨by linarith, fun _ => by linarith⟩
  · have hri : ρ ≤ r i := hmono hit.le
    have hbi : b i = 0 := hbt i hit
    refine ⟨?_, fun h => by rw [hbi] at h; exact absurd h (by norm_num)⟩
    rw [hbi]
    rw [hbi] at h3
    push_cast at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hri hbj]

end Davidiuk2026Chores



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Davidiuk2026Chores in
theorem solution (n mA : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (b : Fin n → ℕ) (t : Fin n) (ht : 1 ≤ r t) (hbt : ∀ j, t < j → b j = 0)
    (hp : IsThresholdProper r (wf (r t) b mA) b t) (i : Fin n) (hi : 1 ≤ wf (r t) b mA i)
    (j : Fin n) :
    (cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - 1 ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) ∧
    (1 ≤ b i → cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - r i ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) := by
  apply Davidiuk2026Chores.lemma_4_1_arch <;> assumption
