-- Prove2me | solution 1 for PottsCIZeroFree.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:30:18.85922+00:00
-- url     : https://prove2.me/submissions/40f831b7-6f3d-4af7-8b79-e9064222b195

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Definitions.hex_1c.hex_a1.Def_PottsCIZeroFree_softKernel

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

section L47Kempe

variable {W : Type*} [Fintype W] {q : ℕ}

/-! ### Kempe components and swaps -/

theorem l47_kadj (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) (a b : W) :
    (kempeGraph E X u c).Adj a b ↔
      E.Adj a b ∧ (X a = X u ∨ X a = c) ∧ (X b = X u ∨ X b = c) := by
  simp only [kempeGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, -, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2.2, h2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h1.ne, Or.inl h2⟩

theorem l47_mem_comp (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) (w : W) :
    w ∈ kempeComp E X u c ↔ Relation.ReflTransGen (kempeGraph E X u c).Adj u w := by
  rw [← SimpleGraph.reachable_iff_reflTransGen]
  rfl

theorem l47_self_mem (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) :
    u ∈ kempeComp E X u c :=
  (l47_mem_comp E X u c u).2 Relation.ReflTransGen.refl

theorem l47_color (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) {w : W}
    (hw : w ∈ kempeComp E X u c) : X w = X u ∨ X w = c := by
  rw [l47_mem_comp] at hw
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hstep _ => exact ((l47_kadj E X u c _ _).1 hstep).2.2

theorem l47_swap_of_mem (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) {w : W}
    (hw : w ∈ kempeComp E X u c) :
    kempeSwap E X u c w = if X w = X u then c else X u := by
  simp only [kempeSwap, if_pos hw]

theorem l47_swap_of_not_mem (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) {w : W}
    (hw : w ∉ kempeComp E X u c) : kempeSwap E X u c w = X w := by
  simp only [kempeSwap, if_neg hw]

theorem l47_swap_self (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) :
    kempeSwap E X u c u = c := by
  rw [l47_swap_of_mem E X u c (l47_self_mem E X u c), if_pos rfl]

theorem l47_swap_color (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) {w : W}
    (hw : w ∈ kempeComp E X u c) :
    kempeSwap E X u c w = c ∨ kempeSwap E X u c w = X u := by
  rw [l47_swap_of_mem E X u c hw]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem l47_card_pos (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) :
    1 ≤ (kempeComp E X u c).ncard :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨u, l47_self_mem E X u c⟩

/-- After a swap, the Kempe component of `u` for the colors `{c, X u}` is the same set. -/
theorem l47_comp_swap (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) :
    kempeComp E (kempeSwap E X u c) u (X u) = kempeComp E X u c := by
  set Y := kempeSwap E X u c with hY
  have hYu : Y u = c := l47_swap_self E X u c
  ext w
  constructor
  · intro hw
    rw [l47_mem_comp] at hw
    induction hw with
    | refl => exact l47_self_mem E X u c
    | @tail b z _ hstep ih =>
      by_contra hz
      have h := (l47_kadj E Y u (X u) b z).1 hstep
      have hYz : Y z = X z := l47_swap_of_not_mem E X u c hz
      rw [hYz, hYu] at h
      apply hz
      rw [l47_mem_comp]
      refine ((l47_mem_comp E X u c b).1 ih).tail ((l47_kadj E X u c b z).2 ⟨h.1, ?_, ?_⟩)
      · exact l47_color E X u c ih
      · rcases h.2.2 with h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
  · intro hw
    rw [l47_mem_comp] at hw
    rw [l47_mem_comp]
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b z hab hstep ih =>
      have hb : b ∈ kempeComp E X u c := (l47_mem_comp E X u c b).2 hab
      have hz : z ∈ kempeComp E X u c := (l47_mem_comp E X u c z).2 (hab.tail hstep)
      refine ih.tail ((l47_kadj E Y u (X u) b z).2 ⟨((l47_kadj E X u c b z).1 hstep).1, ?_, ?_⟩)
      · rw [hYu]; exact l47_swap_color E X u c hb
      · rw [hYu]; exact l47_swap_color E X u c hz

/-- The reverse swap returns to the original coloring. -/
theorem l47_swap_swap (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) (hc : c ≠ X u) :
    kempeSwap E (kempeSwap E X u c) u (X u) = X := by
  have hYu : kempeSwap E X u c u = c := l47_swap_self E X u c
  funext w
  by_cases hw : w ∈ kempeComp E X u c
  · have hw' : w ∈ kempeComp E (kempeSwap E X u c) u (X u) := by
      rw [l47_comp_swap]; exact hw
    rw [l47_swap_of_mem _ _ _ _ hw', hYu, l47_swap_of_mem E X u c hw]
    by_cases h : X w = X u
    · rw [if_pos h, if_pos rfl, h]
    · rw [if_neg h, if_neg (fun h' => hc h'.symm)]
      rcases l47_color E X u c hw with h' | h'
      · exact absurd h' h
      · exact h'.symm
  · have hw' : w ∉ kempeComp E (kempeSwap E X u c) u (X u) := by
      rw [l47_comp_swap]; exact hw
    rw [l47_swap_of_not_mem _ _ _ _ hw', l47_swap_of_not_mem E X u c hw]

/-- A Kempe swap of a proper coloring is proper. -/
theorem l47_swap_proper (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q)
    (hX : ∀ a b, E.Adj a b → X a ≠ X b) (hc : c ≠ X u) :
    ∀ a b, E.Adj a b → kempeSwap E X u c a ≠ kempeSwap E X u c b := by
  intro a b hab
  have hout : ∀ a b, E.Adj a b → a ∈ kempeComp E X u c → b ∉ kempeComp E X u c →
      X b ≠ X u ∧ X b ≠ c := by
    intro a b hab ha hb
    have hcol : ¬ (X b = X u ∨ X b = c) := by
      intro hcol
      apply hb
      rw [l47_mem_comp]
      exact ((l47_mem_comp E X u c a).1 ha).tail
        ((l47_kadj E X u c a b).2 ⟨hab, l47_color E X u c ha, hcol⟩)
    exact ⟨fun h => hcol (Or.inl h), fun h => hcol (Or.inr h)⟩
  by_cases ha : a ∈ kempeComp E X u c <;> by_cases hb : b ∈ kempeComp E X u c
  · rw [l47_swap_of_mem E X u c ha, l47_swap_of_mem E X u c hb]
    have hne := hX a b hab
    rcases l47_color E X u c ha with h1 | h1 <;> rcases l47_color E X u c hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [if_pos h1, if_neg (fun h => hc (h2.symm.trans h))]
      exact hc
    · rw [if_neg (fun h => hc (h1.symm.trans h)), if_pos h2]
      exact fun h => hc h.symm
    · exact absurd (h1.trans h2.symm) hne
  · rw [l47_swap_of_not_mem E X u c hb]
    obtain ⟨h1, h2⟩ := hout a b hab ha hb
    rcases l47_swap_color E X u c ha with h | h
    · rw [h]; exact fun h' => h2 h'.symm
    · rw [h]; exact fun h' => h1 h'.symm
  · rw [l47_swap_of_not_mem E X u c ha]
    obtain ⟨h1, h2⟩ := hout b a hab.symm hb ha
    rcases l47_swap_color E X u c hb with h | h
    · rw [h]; exact h2
    · rw [h]; exact h1
  · rw [l47_swap_of_not_mem E X u c ha, l47_swap_of_not_mem E X u c hb]
    exact hX a b hab

end L47Kempe

section L47Flip

variable {W : Type*} [Fintype W] {q : ℕ}

/-! ### The hard list-flip kernel -/

theorem l47_accept_nonneg {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X : W → Fin q) (u : W) (c : Fin q) :
    0 ≤ acceptProb ρ E L X u c := by
  unfold acceptProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hρ _ (l47_card_pos E X u c)).1 (Nat.cast_nonneg _)
  · exact le_rfl

theorem l47_accept_le_one {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X : W → Fin q) (u : W) (c : Fin q) :
    acceptProb ρ E L X u c ≤ 1 := by
  unfold acceptProb
  split_ifs
  · exact zero_le_one
  · have hk := l47_card_pos E X u c
    have hk' : (1 : ℝ) ≤ ((kempeComp E X u c).ncard : ℝ) := by exact_mod_cast hk
    rw [div_le_one (by linarith)]
    exact (hρ _ hk).2.trans hk'
  · exact zero_le_one

theorem l47_term_nonneg {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X Y : W → Fin q) (u : W) (c : Fin q) :
    0 ≤ acceptProb ρ E L X u c * (if Y = kempeSwap E X u c then 1 else 0) +
      (1 - acceptProb ρ E L X u c) * (if Y = X then 1 else 0) := by
  have h0 := l47_accept_nonneg hρ E L X u c
  have h1 := l47_accept_le_one hρ E L X u c
  apply add_nonneg
  · apply mul_nonneg h0
    split_ifs <;> norm_num
  · apply mul_nonneg (by linarith)
    split_ifs <;> norm_num

theorem l47_flip_nonneg {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X Y : W → Fin q) : 0 ≤ flipKernel ρ E L X Y := by
  unfold flipKernel
  by_cases hW : Fintype.card W = 0
  · rw [if_pos hW]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [if_neg hW]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg
      (fun c _ => l47_term_nonneg hρ E L X Y u c))

theorem l47_flip_sum [DecidableEq W] {ρ : ℕ → ℝ} (hq : 0 < q) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X : W → Fin q) : ∑ Y, flipKernel ρ E L X Y = 1 := by
  unfold flipKernel
  by_cases hW : Fintype.card W = 0
  · simp only [if_pos hW]
    simp
  · simp only [if_neg hW]
    have hterm : ∀ u c, ∑ Y : W → Fin q,
        (acceptProb ρ E L X u c * (if Y = kempeSwap E X u c then 1 else 0) +
          (1 - acceptProb ρ E L X u c) * (if Y = X then 1 else 0)) = 1 := by
      intro u c
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_comm])]
    simp only [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hn : (0 : ℝ) < Fintype.card W := by
      exact_mod_cast Nat.pos_of_ne_zero hW
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    field_simp

/-- A proposal `(u, c)` with `c ≠ Y u` cannot move `X` to `Y ≠ X`. -/
theorem l47_term_zero {ρ : ℕ → ℝ} (E : SimpleGraph W) (L : W → Set (Fin q))
    (X Y : W → Fin q) (hXY : X ≠ Y) (u : W) (c : Fin q) (hc : c ≠ Y u) :
    acceptProb ρ E L X u c * (if Y = kempeSwap E X u c then 1 else 0) +
      (1 - acceptProb ρ E L X u c) * (if Y = X then 1 else 0) = 0 := by
  have h1 : ¬ Y = kempeSwap E X u c := by
    intro h
    apply hc
    rw [h, l47_swap_self]
  rw [if_neg h1, if_neg (fun h => hXY h.symm)]
  ring

/-- Per-vertex reversibility of the proposal `(u, Y u)`. -/
theorem l47_term_symm {ρ : ℕ → ℝ} (E : SimpleGraph W) (L : W → Set (Fin q))
    (X Y : W → Fin q) (hX : IsFeasible E L X) (hY : IsFeasible E L Y) (hXY : X ≠ Y) (u : W) :
    acceptProb ρ E L X u (Y u) * (if Y = kempeSwap E X u (Y u) then 1 else 0) +
      (1 - acceptProb ρ E L X u (Y u)) * (if Y = X then 1 else 0) =
    acceptProb ρ E L Y u (X u) * (if X = kempeSwap E Y u (X u) then 1 else 0) +
      (1 - acceptProb ρ E L Y u (X u)) * (if X = Y then 1 else 0) := by
  have e1 : (if Y = X then (1 : ℝ) else 0) = 0 := if_neg (fun h => hXY h.symm)
  have e2 : (if X = Y then (1 : ℝ) else 0) = 0 := if_neg hXY
  rw [e1, e2, mul_zero, mul_zero, add_zero, add_zero]
  by_cases hu : X u = Y u
  · unfold acceptProb
    rw [if_pos hu.symm, if_pos hu, zero_mul, zero_mul]
  · by_cases hf : Y = kempeSwap E X u (Y u)
    · have hc : Y u ≠ X u := fun h => hu h.symm
      have hback : X = kempeSwap E Y u (X u) := by
        conv_rhs => rw [hf]
        rw [l47_swap_swap E X u (Y u) hc]
      have hcomp : kempeComp E Y u (X u) = kempeComp E X u (Y u) := by
        conv_lhs => rw [hf]
        rw [l47_comp_swap]
      rw [if_pos hf, if_pos hback]
      unfold acceptProb
      rw [if_neg hc, if_neg hu, ← hf, ← hback, if_pos hY.2, if_pos hX.2, hcomp]
    · have hback : ¬ X = kempeSwap E Y u (X u) := by
        intro hb
        apply hf
        conv_rhs => rw [hb]
        rw [l47_swap_swap E Y u (X u) hu]
      rw [if_neg hf, if_neg hback, mul_zero, mul_zero]

/-- Detailed balance of the hard kernel for the uniform law on feasible colorings. -/
theorem l47_flip_symm {ρ : ℕ → ℝ} (E : SimpleGraph W) (L : W → Set (Fin q))
    (X Y : W → Fin q) (hX : IsFeasible E L X) (hY : IsFeasible E L Y) :
    flipKernel ρ E L X Y = flipKernel ρ E L Y X := by
  by_cases hXY : X = Y
  · rw [hXY]
  unfold flipKernel
  by_cases hW : Fintype.card W = 0
  · rw [if_pos hW, if_pos hW, if_neg (fun h => hXY h.symm), if_neg hXY]
  rw [if_neg hW, if_neg hW]
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_eq_single (Y u) (fun c _ hc => l47_term_zero E L X Y hXY u c hc)
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (X u) (fun c _ hc => l47_term_zero E L Y X (Ne.symm hXY) u c hc)
      (fun h => absurd (Finset.mem_univ _) h)]
  exact l47_term_symm E L X Y hX hY hXY u

/-- The hard kernel does not leave the feasible colorings. -/
theorem l47_flip_support {ρ : ℕ → ℝ} (E : SimpleGraph W) (L : W → Set (Fin q))
    (X Y : W → Fin q) (hX : IsFeasible E L X) (hY : ¬ IsFeasible E L Y) :
    flipKernel ρ E L X Y = 0 := by
  have hXY : Y ≠ X := fun h => hY (h ▸ hX)
  unfold flipKernel
  by_cases hW : Fintype.card W = 0
  · rw [if_pos hW, if_neg hXY]
  · rw [if_neg hW]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero
      (fun c _ => ?_)))
    have e1 : (if Y = X then (1 : ℝ) else 0) = 0 := if_neg hXY
    rw [e1, mul_zero, add_zero]
    by_cases hf : Y = kempeSwap E X u c
    · rw [if_pos hf, mul_one]
      unfold acceptProb
      split_ifs with h1 h2
      · rfl
      · exfalso
        apply hY
        rw [hf]
        exact ⟨l47_swap_proper E X u c hX.1 h1, h2⟩
      · rfl
    · rw [if_neg hf, mul_zero]

theorem l47_hard_symm {ρ : ℕ → ℝ} (E : SimpleGraph W) (L : W → Set (Fin q))
    (X Y : W → Fin q) :
    (if IsFeasible E L X then (1 : ℝ) else 0) * flipKernel ρ E L X Y =
      (if IsFeasible E L Y then (1 : ℝ) else 0) * flipKernel ρ E L Y X := by
  by_cases hX : IsFeasible E L X <;> by_cases hY : IsFeasible E L Y
  · rw [if_pos hX, if_pos hY, l47_flip_symm E L X Y hX hY]
  · rw [if_pos hX, if_neg hY, l47_flip_support E L X Y hX hY]; ring
  · rw [if_neg hX, if_pos hY, l47_flip_support E L Y X hY hX]; ring
  · rw [if_neg hX, if_neg hY]; ring

end L47Flip

section L47Soft

variable {W : Type*} [Fintype W] {q : ℕ} {ι : Type*} [Fintype ι]

/-! ### The soft kernel -/

theorem l47_actProb_nonneg (E : SimpleGraph W) (lab : ι → W × Fin q) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (X : W → Fin q) (A : Finset (Sym2 W) × Finset ι) :
    0 ≤ actProb E lab x X A := by
  unfold actProb
  split_ifs
  · exact mul_nonneg (pow_nonneg (by linarith [hx.2]) _) (pow_nonneg hx.1.le _)
  · exact le_rfl

theorem l47_actProb_sum (E : SimpleGraph W) (lab : ι → W × Fin q) (x : ℝ) (X : W → Fin q) :
    ∑ A : Finset (Sym2 W) × Finset ι, actProb E lab x X A = 1 := by
  have key : ∀ A : Finset (Sym2 W) × Finset ι, actProb E lab x X A =
      (if A.1 ⊆ satEdges E X then
        (1 - x) ^ A.1.card * x ^ ((satEdges E X).card - A.1.card) else 0) *
      (if A.2 ⊆ satLabels lab X then
        (1 - x) ^ A.2.card * x ^ ((satLabels lab X).card - A.2.card) else 0) := by
    intro A
    unfold actProb
    by_cases h1 : A.1 ⊆ satEdges E X <;> by_cases h2 : A.2 ⊆ satLabels lab X
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, pow_add, pow_add]
      ring
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
  rw [Finset.sum_congr rfl (fun A _ => key A), Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
  have hf1 : Finset.univ.filter (fun A1 : Finset (Sym2 W) => A1 ⊆ satEdges E X) =
      (satEdges E X).powerset := by
    ext A1; simp
  have hf2 : Finset.univ.filter (fun A2 : Finset ι => A2 ⊆ satLabels lab X) =
      (satLabels lab X).powerset := by
    ext A2; simp
  rw [hf1, hf2, Finset.sum_pow_mul_eq_add_pow, Finset.sum_pow_mul_eq_add_pow]
  simp

theorem l47_soft_stochastic [DecidableEq W] {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (hq : 0 < q)
    {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (E : SimpleGraph W) (lab : ι → W × Fin q) :
    MarkovMixing.IsStochastic (softKernel ρ x E lab) := by
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · exact Finset.sum_nonneg (fun A _ => mul_nonneg (l47_actProb_nonneg E lab hx X A)
      (l47_flip_nonneg hρ _ _ X Y))
  · unfold softKernel
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, l47_flip_sum hq, mul_one]
    exact l47_actProb_sum E lab x X

theorem l47_comp_empty (E : SimpleGraph W) (X : W → Fin q) (u : W) (c : Fin q) :
    kempeComp (activeGraph E ∅) X u c = {u} := by
  ext w
  rw [l47_mem_comp, Set.mem_singleton_iff]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      have := ((l47_kadj _ X u c _ _).1 hstep).1
      simp [activeGraph] at this
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- With no active constraint, a one-site recoloring has positive probability. -/
theorem l47_soft_update_pos [DecidableEq W] {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (hρ1 : 0 < ρ 1)
    (hq : 0 < q)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (E : SimpleGraph W) (lab : ι → W × Fin q)
    (X : W → Fin q) (u : W) (c : Fin q) (hc : c ≠ X u) :
    0 < softKernel ρ x E lab X (Function.update X u c) := by
  unfold softKernel
  have hnn : ∀ A ∈ (Finset.univ : Finset (Finset (Sym2 W) × Finset ι)),
      0 ≤ actProb E lab x X A *
        flipKernel ρ (activeGraph E A.1) (activeList lab A.2) X (Function.update X u c) :=
    fun A _ => mul_nonneg (l47_actProb_nonneg E lab hx X A) (l47_flip_nonneg hρ _ _ _ _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ (∅, ∅)))
  apply mul_pos
  · unfold actProb
    rw [if_pos ⟨Finset.empty_subset _, Finset.empty_subset _⟩]
    simp only [Finset.card_empty, add_zero, pow_zero, one_mul, Nat.sub_zero]
    exact pow_pos hx.1 _
  · simp only
    unfold flipKernel
    have hW : Fintype.card W ≠ 0 := by
      have : Nonempty W := ⟨u⟩
      exact Fintype.card_ne_zero
    rw [if_neg hW]
    apply mul_pos (by
      have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Nat.pos_of_ne_zero hW
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      positivity)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun u' _ => Finset.sum_nonneg (fun c' _ => l47_term_nonneg hρ _ _ X _ u' c'))
      (Finset.mem_univ u))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun c' _ => l47_term_nonneg hρ _ _ X _ u c') (Finset.mem_univ c))
    have hswap : Function.update X u c = kempeSwap (activeGraph E ∅) X u c := by
      funext w
      unfold kempeSwap
      rw [l47_comp_empty]
      by_cases hw : w = u
      · subst hw
        simp
      · rw [Function.update_of_ne hw, if_neg (by simpa using hw)]
    have hacc : acceptProb ρ (activeGraph E ∅) (activeList lab ∅) X u c = ρ 1 := by
      unfold acceptProb
      rw [if_neg hc, if_pos (fun w => by simp [activeList]), l47_comp_empty,
        Set.ncard_singleton]
      simp
    rw [if_pos hswap, if_neg (fun h => hc (by rw [← h]; simp)), hacc]
    simpa using hρ1

end L47Soft

section L47Irred

variable {W : Type*} [Fintype W] {q : ℕ}

theorem l47_pow_nonneg [DecidableEq W] (P : Matrix (W → Fin q) (W → Fin q) ℝ)
    (hP : ∀ X Y, 0 ≤ P X Y)
    (t : ℕ) : ∀ X Y, 0 ≤ (P ^ t) X Y := by
  induction t with
  | zero =>
    intro X Y
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    intro X Y
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun Z _ => mul_nonneg (ih X Z) (hP Z Y))

theorem l47_irred [DecidableEq W] (P : Matrix (W → Fin q) (W → Fin q) ℝ)
    (hP : ∀ X Y, 0 ≤ P X Y)
    (h1 : ∀ X u c, c ≠ X u → 0 < P X (Function.update X u c)) :
    MarkovMixing.Irreducible P := by
  have main : ∀ n : ℕ, ∀ X Y : W → Fin q,
      (Finset.univ.filter (fun w => X w ≠ Y w)).card = n → ∃ t : ℕ, 0 < (P ^ t) X Y := by
    intro n
    induction n with
    | zero =>
      intro X Y h
      have hXY : X = Y := by
        funext w
        by_contra hw
        have : w ∈ Finset.univ.filter (fun w => X w ≠ Y w) := by simp [hw]
        rw [Finset.card_eq_zero] at h
        rw [h] at this
        simp at this
      subst hXY
      exact ⟨0, by rw [pow_zero, Matrix.one_apply_eq]; norm_num⟩
    | succ n ih =>
      intro X Y h
      obtain ⟨w, hw⟩ : (Finset.univ.filter (fun w => X w ≠ Y w)).Nonempty := by
        rw [← Finset.card_pos, h]; omega
      have hw' : X w ≠ Y w := (Finset.mem_filter.1 hw).2
      set Z := Function.update X w (Y w) with hZ
      have hfil : Finset.univ.filter (fun v => Z v ≠ Y v) =
          (Finset.univ.filter (fun v => X v ≠ Y v)).erase w := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hv : v = w
        · subst hv
          simp [hZ]
        · simp [hZ, hv]
      have hcard : (Finset.univ.filter (fun v => Z v ≠ Y v)).card = n := by
        rw [hfil, Finset.card_erase_of_mem hw, h]
        rfl
      obtain ⟨t, ht⟩ := ih Z Y hcard
      refine ⟨t + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      have hnn : ∀ V ∈ (Finset.univ : Finset (W → Fin q)), 0 ≤ P X V * (P ^ t) V Y :=
        fun V _ => mul_nonneg (hP X V) (l47_pow_nonneg P hP t V Y)
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ Z))
      exact mul_pos (h1 X w (Y w) (fun h => hw' h.symm)) ht
  intro X Y
  exact main _ X Y rfl

end L47Irred

/-! ### The joint weight of `(σ, A)` (the computation behind Lemma 4.4) -/

section L47JointGeneric

variable {W : Type*} [Fintype W] {q : ℕ} {ι : Type*} [Fintype ι]

/-- The edges of `E` that are monochromatic under `X`. -/
noncomputable def l47MonoFree (E : SimpleGraph W) (X : W → Fin q) : Finset (Sym2 W) :=
  E.edgeFinset.filter (fun e => (e.map X).IsDiag)

/-- The labeled constraints violated by `X`. -/
noncomputable def l47MonoLab (lab : ι → W × Fin q) (X : W → Fin q) : Finset ι :=
  Finset.univ.filter (fun i => X (lab i).1 = (lab i).2)

theorem l47_satEdges_card (E : SimpleGraph W) (X : W → Fin q) :
    (satEdges E X).card + (l47MonoFree E X).card = E.edgeFinset.card := by
  unfold satEdges l47MonoFree
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

theorem l47_satLabels_card (lab : ι → W × Fin q) (X : W → Fin q) :
    (satLabels lab X).card + (l47MonoLab lab X).card = Fintype.card ι := by
  unfold satLabels l47MonoLab
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- Given that the active edges are edges of `E` (witnessed by some coloring `X₀` satisfying
them), `A` consists of constraints satisfied by `X` iff `X` is feasible for `F_A`. -/
theorem l47_feasible_iff (E : SimpleGraph W) (lab : ι → W × Fin q) (X X₀ : W → Fin q)
    (A : Finset (Sym2 W) × Finset ι) (h0 : A.1 ⊆ satEdges E X₀) :
    (A.1 ⊆ satEdges E X ∧ A.2 ⊆ satLabels lab X) ↔
      IsFeasible (activeGraph E A.1) (activeList lab A.2) X := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v huv => ?_, fun u => ?_⟩
    · rw [activeGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj] at huv
      have := h1 huv.2.1
      simp only [satEdges, Finset.mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff] at this
      exact this.2
    · simp only [activeList, Set.mem_ofPred_eq]
      intro i hi hlab
      have := h2 hi
      simp only [satLabels, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [hlab] at this
      exact this rfl
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun i hi => ?_⟩
    · have heE := h0 he
      induction e using Sym2.ind with
      | h u v =>
        simp only [satEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at heE
        simp only [satEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff]
        refine ⟨heE.1, h1 u v ?_⟩
        rw [activeGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨heE.1, he, heE.1.ne⟩
    · simp only [satLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      have h2' := h2 (lab i).1
      simp only [activeList, Set.mem_ofPred_eq] at h2'
      exact h2' i hi (by rw [h])

end L47JointGeneric

section L47JointPinned

variable {V : Type*} [Fintype V]

theorem l47_pin_subset (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ⊆
      {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
  rintro e ⟨he, hΛ, hd⟩
  refine ⟨he, ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ Λ := hΛ a (Sym2.mem_mk_left a b)
    have hb : b ∈ Λ := hΛ b (Sym2.mem_mk_right a b)
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
    simp [extend, ha, hb, hd]

/-- `pinExp` counts the monochromatic free edges plus the violated labeled free–pinned
constraints. -/
theorem l47_pinExp_eq (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (σ : {v // v ∉ Λ} → Fin q) :
    pinExp G Λ τ σ =
      (l47MonoFree (freeGraph G Λ) σ).card + (l47MonoLab (fpLabel G Λ τ) σ).card := by
  have hsub := l47_pin_subset G Λ τ σ
  have h1 : pinExp G Λ τ σ =
      ({e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ σ)).IsDiag} \
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag}).ncard := by
    rw [Set.ncard_sdiff hsub]
    rfl
  rw [h1, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {e : Sym2 V | ∀ v ∈ e, v ∉ Λ}]
  have hinj3 : Function.Injective (Sym2.map (Subtype.val : {v // v ∉ Λ} → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hinj4 : Function.Injective (fun i : FPEdge G Λ => s(i.1.1, i.1.2)) := by
    rintro ⟨⟨u, p⟩, hu, hp, _⟩ ⟨⟨u', p'⟩, hu', hp', _⟩ hij
    simp only [Sym2.eq_iff] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp' hu
  have h3 : ({e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ σ)).IsDiag} \
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag}) ∩
        {e : Sym2 V | ∀ v ∈ e, v ∉ Λ} =
      Sym2.map Subtype.val ''
        ((l47MonoFree (freeGraph G Λ) σ : Finset (Sym2 {v // v ∉ Λ})) :
          Set (Sym2 {v // v ∉ Λ})) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨⟨⟨hadj, hd⟩, -⟩, hq⟩ := he
        simp only [Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hq
        refine ⟨s(⟨a, hq.1⟩, ⟨b, hq.2⟩), ?_, rfl⟩
        simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff, extend,
          hq.1, hq.2, dif_neg, not_false_eq_true] at hadj hd
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 ?_, ?_⟩)
        · exact hadj
        · rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
          exact hd
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | h a b =>
        obtain ⟨he1, he2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he')
        have hadj : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.1 he1
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at he2
        simp [Set.mem_sdiff, extend, a.2, b.2, hadj, he2]
  have h4 : ({e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ σ)).IsDiag} \
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag}) \
        {e : Sym2 V | ∀ v ∈ e, v ∉ Λ} =
      (fun i : FPEdge G Λ => s(i.1.1, i.1.2)) ''
        ((l47MonoLab (fpLabel G Λ τ) σ : Finset (FPEdge G Λ)) : Set (FPEdge G Λ)) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨⟨⟨hadj, hd⟩, hnot⟩, hnq⟩ := he
        simp only [Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
          Sym2.map_mk, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet] at hnot hnq hd hadj
        by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ
        · exfalso
          simp only [extend, ha, hb, dif_pos] at hd
          exact hnot ⟨hadj, ⟨ha, hb⟩, hd⟩
        · refine ⟨⟨(b, a), hb, ha, hadj.symm⟩, ?_, Sym2.eq_swap⟩
          simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd.symm⟩)
        · refine ⟨⟨(a, b), ha, hb, hadj⟩, ?_, rfl⟩
          simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
        · exact absurd ⟨ha, hb⟩ hnq
    · rintro ⟨⟨⟨u, p⟩, hu, hp, hadj⟩, hi, rfl⟩
      have hi' : σ ⟨u, hu⟩ = τ p := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      simp [Set.mem_sdiff, extend, hu, hp, hadj, hi']
  rw [h3, h4, Set.ncard_image_of_injective _ hinj3, Set.ncard_image_of_injective _ hinj4,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- The total number of constraints: free edges plus labeled free–pinned edges. -/
noncomputable def l47M (G : SimpleGraph V) (Λ : Set V) : ℕ :=
  (freeGraph G Λ).edgeFinset.card + Fintype.card (FPEdge G Λ)

theorem l47_identity (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (σ : {v // v ∉ Λ} → Fin q) :
    pinExp G Λ τ σ + (satEdges (freeGraph G Λ) σ).card + (satLabels (fpLabel G Λ τ) σ).card =
      l47M G Λ := by
  rw [l47_pinExp_eq]
  have e1 := l47_satEdges_card (freeGraph G Λ) σ
  have e2 := l47_satLabels_card (fpLabel G Λ τ) σ
  unfold l47M
  omega

theorem l47_term (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (x : ℝ)
    (A : Finset (Sym2 {v // v ∉ Λ}) × Finset (FPEdge G Λ)) (σ : {v // v ∉ Λ} → Fin q) :
    pinnedGibbs G Λ τ x σ * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ A =
      if A.1 ⊆ satEdges (freeGraph G Λ) σ ∧ A.2 ⊆ satLabels (fpLabel G Λ τ) σ then
        (1 - x) ^ (A.1.card + A.2.card) * x ^ (l47M G Λ - (A.1.card + A.2.card)) /
          normPinnedAt G Λ τ x
      else 0 := by
  unfold actProb pinnedGibbs
  split_ifs with h
  · have hid := l47_identity G Λ τ σ
    have c1 := Finset.card_le_card h.1
    have c2 := Finset.card_le_card h.2
    rw [show l47M G Λ - (A.1.card + A.2.card) = pinExp G Λ τ σ +
        (((satEdges (freeGraph G Λ) σ).card - A.1.card) +
          ((satLabels (fpLabel G Λ τ) σ).card - A.2.card)) by omega, pow_add]
    ring
  · ring

end L47JointPinned

section L47Pinned

variable {V : Type*} [Fintype V]

/-- For `x > 0` every coloring has positive weight, so `Ẑ^τ_G(x) > 0` (`q ≥ 1`). -/
theorem l47_normPinnedAt_pos (G : SimpleGraph V) (Λ : Set V) {q : ℕ}
    (hq : 0 < q) (τ : V → Fin q) {x : ℝ} (hx : 0 < x) : 0 < normPinnedAt G Λ τ x := by
  unfold normPinnedAt
  have : Nonempty ({v // v ∉ Λ} → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  exact Finset.sum_pos (fun φ _ => pow_pos hx _) Finset.univ_nonempty

theorem l47_gibbs_nonneg (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (hq : 0 < q) (τ : V → Fin q)
    {x : ℝ} (hx : 0 < x) (φ : {v // v ∉ Λ} → Fin q) : 0 ≤ pinnedGibbs G Λ τ x φ := by
  unfold pinnedGibbs
  exact div_nonneg (pow_nonneg hx.le _) (l47_normPinnedAt_pos G Λ hq τ hx).le

theorem l47_gibbs_dist (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (hq : 0 < q) (τ : V → Fin q)
    {x : ℝ} (hx : 0 < x) : MarkovMixing.IsDist (pinnedGibbs G Λ τ x) := by
  refine ⟨l47_gibbs_nonneg G Λ hq τ hx, ?_⟩
  unfold pinnedGibbs
  rw [← Finset.sum_div]
  exact div_self (l47_normPinnedAt_pos G Λ hq τ hx).ne'

/-- The joint weight of `(σ, A)` is a constant times the indicator of `σ ∈ Ω_{F_A}`
(the identity behind Lemma 4.4). -/
theorem l47_joint {q : ℕ} (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q) (x : ℝ)
    (A : Finset (Sym2 {v // v ∉ Λ}) × Finset (FPEdge G Λ)) :
    ∃ C : ℝ, ∀ σ,
      pinnedGibbs G Λ τ x σ * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ A =
      C * (if IsFeasible (activeGraph (freeGraph G Λ) A.1) (activeList (fpLabel G Λ τ) A.2) σ
        then 1 else 0) := by
  by_cases h0 : ∃ σ₀ : {v // v ∉ Λ} → Fin q, A.1 ⊆ satEdges (freeGraph G Λ) σ₀
  · obtain ⟨σ₀, hσ₀⟩ := h0
    refine ⟨(1 - x) ^ (A.1.card + A.2.card) * x ^ (l47M G Λ - (A.1.card + A.2.card)) /
      normPinnedAt G Λ τ x, fun σ => ?_⟩
    rw [l47_term]
    by_cases hF :
      IsFeasible (activeGraph (freeGraph G Λ) A.1) (activeList (fpLabel G Λ τ) A.2) σ
    · rw [if_pos ((l47_feasible_iff _ _ σ σ₀ A hσ₀).mpr hF), if_pos hF, mul_one]
    · rw [if_neg (fun h => hF ((l47_feasible_iff _ _ σ σ₀ A hσ₀).mp h)), if_neg hF,
        mul_zero]
  · refine ⟨0, fun σ => ?_⟩
    rw [l47_term, if_neg (fun h => h0 ⟨σ, h.1⟩), zero_mul]

end L47Pinned

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q : ℕ) (hq : 0 < q) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Λ : Set V) (τ : V → Fin q) (ρ : ℕ → ℝ) (hρ : IsProfile ρ) (x : ℝ)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    MarkovMixing.IsStochastic (pinnedSoftKernel ρ x G Λ τ) ∧
      MarkovMixing.DetailedBalance (pinnedSoftKernel ρ x G Λ τ) (pinnedGibbs G Λ τ x) ∧
      MarkovMixing.IsStationary (pinnedSoftKernel ρ x G Λ τ) (pinnedGibbs G Λ τ x) ∧
      (0 < ρ 1 → MarkovMixing.Irreducible (pinnedSoftKernel ρ x G Λ τ)) := by
  have hst : MarkovMixing.IsStochastic (pinnedSoftKernel ρ x G Λ τ) :=
    l47_soft_stochastic hρ hq hx (freeGraph G Λ) (fpLabel G Λ τ)
  have hdb :
      MarkovMixing.DetailedBalance (pinnedSoftKernel ρ x G Λ τ) (pinnedGibbs G Λ τ x) := by
    intro X Y
    simp only [pinnedSoftKernel, softKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    obtain ⟨C, hC⟩ := l47_joint G Λ τ x A
    rw [← mul_assoc, ← mul_assoc, hC X, hC Y, mul_assoc, mul_assoc, l47_hard_symm]
  refine ⟨hst, hdb, ⟨l47_gibbs_dist G Λ hq τ hx.1, ?_⟩, fun hρ1 => ?_⟩
  · funext Y
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_congr rfl (fun X _ => hdb X Y), ← Finset.mul_sum, hst.2 Y, mul_one]
  · exact l47_irred _ hst.1
      (fun X u c hc =>
        l47_soft_update_pos hρ hρ1 hq hx (freeGraph G Λ) (fpLabel G Λ τ) X u c hc)
