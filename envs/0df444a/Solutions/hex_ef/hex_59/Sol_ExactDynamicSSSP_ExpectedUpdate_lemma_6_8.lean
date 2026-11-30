-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:41:31.357081+00:00
-- url     : https://prove2.me/submissions/75828c6e-80ff-4891-9c7e-62a3561c8ed2

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

open Finset

section Bern

variable {α : Type*} [DecidableEq α]

def bw (p : ℝ) (O S : Finset α) : ℝ := p ^ S.card * (1 - p) ^ (O.card - S.card)

def Ex (p : ℝ) (O : Finset α) (h : Finset α → ℝ) : ℝ := ∑ S ∈ O.powerset, bw p O S * h S

theorem Ex_congr (p : ℝ) (O : Finset α) (h h' : Finset α → ℝ) (hh : ∀ S ⊆ O, h S = h' S) :
    Ex p O h = Ex p O h' := by
  unfold Ex
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [hh S (Finset.mem_powerset.1 hS)]

theorem Ex_const (p : ℝ) (O : Finset α) (c : ℝ) : Ex p O (fun _ => c) = c := by
  unfold Ex bw
  rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]; simp

theorem Ex_mono (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (O : Finset α) (h h' : Finset α → ℝ)
    (hh : ∀ S ⊆ O, h S ≤ h' S) : Ex p O h ≤ Ex p O h' := by
  unfold Ex
  refine Finset.sum_le_sum fun S hS => ?_
  have : 0 ≤ bw p O S := by unfold bw; have : 0 ≤ 1 - p := by linarith
                            positivity
  exact mul_le_mul_of_nonneg_left (hh S (Finset.mem_powerset.1 hS)) this

theorem Ex_empty (p : ℝ) (h : Finset α → ℝ) : Ex p (∅ : Finset α) h = h ∅ := by
  unfold Ex bw; simp

theorem Ex_split (p : ℝ) (X Y : Finset α) (hXY : Disjoint X Y) (h : Finset α → ℝ) :
    Ex p (X ∪ Y) h = Ex p X (fun A => Ex p Y (fun B => h (A ∪ B))) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product' (f := fun A B => bw p X A * (bw p Y B * h (A ∪ B)))]
  symm
  refine Finset.sum_nbij' (fun AB => AB.1 ∪ AB.2) (fun S => (S ∩ X, S ∩ Y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    simp only [Finset.mem_powerset]
    exact Finset.union_subset_union hAB.1 hAB.2
  · intro S hS
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    have hBX : B ∩ X = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact (hXY.mono_right hAB.2).symm
    have hAY : A ∩ Y = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact hXY.mono_left hAB.1
    simp only [Finset.union_inter_distrib_right, hBX, hAY, Finset.union_empty, Finset.empty_union,
      Finset.inter_eq_left.2 hAB.1, Finset.inter_eq_left.2 hAB.2]
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hS]
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    simp only
    have hdis : Disjoint A B := (hXY.mono_left hAB.1).mono_right hAB.2
    unfold bw
    rw [Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hXY]
    have h1 := Finset.card_le_card hAB.1
    have h2 := Finset.card_le_card hAB.2
    rw [show X.card + Y.card - (A.card + B.card) = (X.card - A.card) + (Y.card - B.card) by omega,
      pow_add, pow_add]
    ring

theorem Ex_local (p : ℝ) (O Z : Finset α) (hZ : Z ⊆ O) (h : Finset α → ℝ)
    (hloc : ∀ S ⊆ O, h S = h (S ∩ Z)) : Ex p O h = Ex p Z h := by
  have hO : O = Z ∪ (O \ Z) := (Finset.union_sdiff_of_subset hZ).symm
  have hd : Disjoint Z (O \ Z) := Finset.disjoint_sdiff
  rw [hO, Ex_split p Z (O \ Z) hd]
  refine Ex_congr p Z _ _ fun A hA => ?_
  rw [Ex_congr p (O \ Z) _ (fun _ => h A), Ex_const]
  intro B hB
  have hsub : A ∪ B ⊆ O := by
    rw [hO]; exact Finset.union_subset_union hA hB
  rw [hloc _ hsub]
  congr 1
  have hBZ : B ∩ Z = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty]
    exact (hd.mono_right hB).symm
  rw [Finset.union_inter_distrib_right, hBZ, Finset.union_empty, Finset.inter_eq_left.2 hA]

theorem Ex_ite_empty (p : ℝ) (O : Finset α) (a b : ℝ) :
    Ex p O (fun B => if B = ∅ then a else b) = (1 - p) ^ O.card * a + (1 - (1 - p) ^ O.card) * b := by
  have : (fun B : Finset α => if B = ∅ then a else b) =
      fun B => b + (if B = ∅ then a - b else 0) := by
    funext B; split_ifs <;> ring
  rw [this]
  unfold Ex
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := Ex_const p O b
  unfold Ex at h1
  rw [h1]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.empty_mem_powerset, if_true]
  unfold bw; simp; ring

end Bern


def Kb (q : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, φ => φ 0
  | m + 1, φ => Kb q m (fun b => (1 - q) * φ b + q * φ (b + 1))

theorem Kb_succ (q : ℝ) (m : ℕ) (φ : ℕ → ℝ) :
    Kb q (m + 1) φ = Kb q m (fun b => (1 - q) * φ b + q * φ (b + 1)) := rfl

theorem Kb_congr (q : ℝ) (m : ℕ) (φ ψ : ℕ → ℝ) (h : ∀ b ≤ m, φ b = ψ b) : Kb q m φ = Kb q m ψ := by
  induction m generalizing φ ψ with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ]
    exact ih _ _ fun b hb => by rw [h b (by omega), h (b + 1) (by omega)]

theorem Kb_const (q : ℝ) (m : ℕ) (c : ℝ) : Kb q m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ]
    have : (fun _ : ℕ => (1 - q) * c + q * c) = fun _ => c := by funext; ring
    rw [this, ih]

theorem Kb_add (q : ℝ) (m : ℕ) (φ ψ : ℕ → ℝ) :
    Kb q m (fun b => φ b + ψ b) = Kb q m φ + Kb q m ψ := by
  induction m generalizing φ ψ with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ, Kb_succ, ← ih]
    congr 1; funext b; ring

theorem Kb_smul (q : ℝ) (m : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    Kb q m (fun b => c * φ b) = c * Kb q m φ := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ, ← ih]
    congr 1; funext b; ring

theorem Kb_mono (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) (φ ψ : ℕ → ℝ)
    (h : ∀ b ≤ m, φ b ≤ ψ b) : Kb q m φ ≤ Kb q m ψ := by
  induction m generalizing φ ψ with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ]
    refine ih _ _ fun b hb => ?_
    have h1 := h b (by omega)
    have h2 := h (b + 1) (by omega)
    have : 0 ≤ 1 - q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 this, mul_le_mul_of_nonneg_left h2 hq0]

theorem Kb_pow (q : ℝ) (m : ℕ) (x : ℝ) : Kb q m (fun b => x ^ b) = (1 - q + q * x) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ]
    have : (fun b : ℕ => (1 - q) * x ^ b + q * x ^ (b + 1)) = fun b => (1 - q + q * x) * x ^ b := by
      funext b; ring
    rw [this, Kb_smul, ih]; ring

theorem Kb_id (q : ℝ) (m : ℕ) : Kb q m (fun b => (b : ℝ)) = m * q := by
  induction m with
  | zero => simp [Kb]
  | succ m ih =>
    rw [Kb_succ]
    have : (fun b : ℕ => (1 - q) * (b : ℝ) + q * ((b + 1 : ℕ) : ℝ)) = fun b : ℕ => (b : ℝ) + q := by
      funext b; push_cast; ring
    rw [this, Kb_add, ih, Kb_const]; push_cast; ring

theorem Kb_zero_q (m : ℕ) (φ : ℕ → ℝ) : Kb 0 m φ = φ 0 := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih => rw [Kb_succ, ih]; ring


section Layer

variable {β : Type*} [DecidableEq β]

def layer (F W : Finset β) (A : Finset (β × β)) : Finset β :=
  W.filter fun y => ∃ x ∈ F, (x, y) ∈ A

theorem layer_insert (F W : Finset β) (y : β) (hy : y ∉ W) (A B : Finset (β × β))
    (hA : A ⊆ F ×ˢ W) (hB : B ⊆ F ×ˢ {y}) :
    (layer F (insert y W) (A ∪ B)).card = (layer F W A).card + (if B = ∅ then 0 else 1) := by
  have key : layer F (insert y W) (A ∪ B) =
      if B = ∅ then layer F W A else insert y (layer F W A) := by
    ext w
    simp only [layer, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    have hAy : ∀ x, (x, y) ∉ A := fun x hx => hy (Finset.mem_product.1 (hA hx)).2
    have hBw : ∀ x w, (x, w) ∈ B → w = y := fun x w hx =>
      Finset.mem_singleton.1 (Finset.mem_product.1 (hB hx)).2
    split_ifs with hB0
    · subst hB0
      simp only [Finset.notMem_empty, or_false, Finset.mem_filter]
      constructor
      · rintro ⟨hw | hw, x, hx, hxA⟩
        · subst hw; exact absurd hxA (hAy x)
        · exact ⟨hw, x, hx, hxA⟩
      · rintro ⟨hw, x, hx, hxA⟩; exact ⟨Or.inr hw, x, hx, hxA⟩
    · simp only [Finset.mem_insert, Finset.mem_filter]
      obtain ⟨⟨x0, y0⟩, he⟩ := Finset.nonempty_iff_ne_empty.2 hB0
      have hx0 : x0 ∈ F := (Finset.mem_product.1 (hB he)).1
      have hy0 : y0 = y := hBw _ _ he
      constructor
      · rintro ⟨hw | hw, x, hx, hxA | hxB⟩
        · exact Or.inl hw
        · exact Or.inl hw
        · exact Or.inr ⟨hw, x, hx, hxA⟩
        · exact Or.inl (hBw _ _ hxB)
      · rintro (hw | ⟨hw, x, hx, hxA⟩)
        · subst hw; subst hy0; exact ⟨Or.inl rfl, x0, hx0, Or.inr he⟩
        · exact ⟨Or.inr hw, x, hx, Or.inl hxA⟩
  rw [key]
  split_ifs with hB0
  · simp
  · rw [Finset.card_insert_of_notMem]
    intro hm; exact hy (Finset.mem_filter.1 hm).1

theorem Ex_layer (p : ℝ) (F : Finset β) (W : Finset β) (φ : ℕ → ℝ) :
    Ex p (F ×ˢ W) (fun A => φ (layer F W A).card) = Kb (1 - (1 - p) ^ F.card) W.card φ := by
  induction W using Finset.induction_on generalizing φ with
  | empty =>
    simp only [Finset.product_empty, Ex_empty, Finset.card_empty]
    rfl
  | insert y W hy ih =>
    have hsplit : F ×ˢ insert y W = F ×ˢ W ∪ F ×ˢ {y} := by
      rw [Finset.insert_eq, Finset.product_union, Finset.union_comm]
    have hdis : Disjoint (F ×ˢ W) (F ×ˢ {y}) := by
      rw [Finset.disjoint_product]; right
      exact Finset.disjoint_singleton_right.2 hy
    rw [hsplit, Ex_split p _ _ hdis, Finset.card_insert_of_notMem hy, Kb_succ, ← ih]
    refine Ex_congr p _ _ _ fun A hA => ?_
    rw [Ex_congr p (F ×ˢ {y}) _
      (fun B => if B = ∅ then φ (layer F W A).card else φ ((layer F W A).card + 1)),
      Ex_ite_empty]
    · rw [Finset.card_product, Finset.card_singleton, mul_one]; ring
    · intro B hB
      rw [layer_insert F W y hy A B hA hB]
      split_ifs <;> simp

end Layer


section BFS

variable {β : Type*} [DecidableEq β] [Fintype β]

def nxt (S : Finset (β × β)) (V F : Finset β) : Finset β := layer F Vᶜ S

def bfsStep (S : Finset (β × β)) (st : Finset β × Finset β) : Finset β × Finset β :=
  (st.1 ∪ nxt S st.1 st.2, nxt S st.1 st.2)

def bfs (S : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) : Finset β × Finset β :=
  (bfsStep S)^[k] st

theorem bfs_succ (S : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) :
    bfs S st (k + 1) = bfs S (bfsStep S st) k := by
  unfold bfs; rw [Function.iterate_succ_apply]

theorem bfs_succ' (S : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) :
    bfs S st (k + 1) = bfsStep S (bfs S st k) := by
  unfold bfs; rw [Function.iterate_succ_apply']

theorem nxt_subset_compl (S : Finset (β × β)) (V F : Finset β) : nxt S V F ⊆ Vᶜ :=
  Finset.filter_subset _ _

theorem bfs_local (k : ℕ) : ∀ (V F : Finset β) (S S' : Finset (β × β)),
    (∀ x y, (x ∈ F ∨ x ∉ V) → ((x, y) ∈ S ↔ (x, y) ∈ S')) → bfs S (V, F) k = bfs S' (V, F) k := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro V F S S' hSS
    have hn : nxt S V F = nxt S' V F := by
      unfold nxt layer
      refine Finset.filter_congr fun y _ => ?_
      constructor
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hSS x y (Or.inl hx)).1 h⟩
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hSS x y (Or.inl hx)).2 h⟩
    rw [bfs_succ, bfs_succ]
    unfold bfsStep
    simp only
    rw [hn]
    apply ih
    intro x y hx
    apply hSS
    right
    rcases hx with hx | hx
    · exact Finset.mem_compl.1 (nxt_subset_compl S' V F hx)
    · intro hV; exact hx (Finset.mem_union_left _ hV)

end BFS

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

open Finset MeasureTheory ProbabilityTheory ExactDynamicSSSP.ExpectedUpdate
open scoped ENNReal

def bt (N : ℕ) (p : ℝ) (k : ℕ) : ℝ := (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

theorem bt_ratio (N : ℕ) (p : ℝ) (k : ℕ) (hk : k < N) :
    bt N p (k + 1) * ((k + 1 : ℝ) * (1 - p)) = bt N p k * (((N - k : ℕ) : ℝ) * p) := by
  unfold bt
  have hc := Nat.choose_succ_right_eq N k
  have hc' : ((N.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hpow : (1 - p) ^ (N - k) = (1 - p) ^ (N - (k + 1)) * (1 - p) := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow, pow_succ p k]
  push_cast at hc' ⊢
  linear_combination (p ^ k * (1 - p) ^ (N - (k + 1)) * (1 - p) * p) * hc'

theorem bt_le_mode (N j : ℕ) (hjN : j ≤ N) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    bt N ((j : ℝ) / N) k ≤ bt N ((j : ℝ) / N) j := by
  set p : ℝ := (j : ℝ) / N with hp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hNr]; exact_mod_cast hjN
  have btnn : ∀ k, 0 ≤ bt N p k := fun k => by
    unfold bt; have : 0 ≤ 1 - p := by linarith
    positivity
  rcases eq_or_lt_of_le hjN with hjN' | hjN'
  · -- p = 1
    subst hjN'
    have hp1' : p = 1 := by rw [hp, div_self hNr.ne']
    rcases eq_or_lt_of_le hk with hk' | hk'
    · rw [hk']
    · unfold bt
      rw [hp1', sub_self, zero_pow (by omega)]
      simp
  have hpl : p < 1 := by rw [hp, div_lt_one hNr]; exact_mod_cast hjN'
  have h1p : 0 < 1 - p := by linarith
  -- key ratio facts
  have up : ∀ k, k < j → bt N p k ≤ bt N p (k + 1) := by
    intro k hkj
    have hr := bt_ratio N p k (by omega)
    have hpos : 0 < (k + 1 : ℝ) * (1 - p) := by positivity
    have hcmp : (k + 1 : ℝ) * (1 - p) ≤ ((N - k : ℕ) : ℝ) * p := by
      rw [Nat.cast_sub (by omega), hp]
      rw [show ((k : ℝ) + 1) * (1 - (j : ℝ) / N) = ((k + 1) * (N - j)) / N by field_simp]
      rw [show ((N : ℝ) - k) * ((j : ℝ) / N) = ((N - k) * j) / N by field_simp]
      apply div_le_div_of_nonneg_right _ hNr.le
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
      nlinarith
    have := mul_le_mul_of_nonneg_left hcmp (btnn k)
    rw [← hr] at this
    exact le_of_mul_le_mul_right this hpos
  have down : ∀ k, j ≤ k → k < N → bt N p (k + 1) ≤ bt N p k := by
    intro k hjk hkN
    have hr := bt_ratio N p k hkN
    have hpos : 0 < (k + 1 : ℝ) * (1 - p) := by positivity
    have hcmp : ((N - k : ℕ) : ℝ) * p ≤ (k + 1 : ℝ) * (1 - p) := by
      rw [Nat.cast_sub (by omega), hp]
      rw [show ((k : ℝ) + 1) * (1 - (j : ℝ) / N) = ((k + 1) * (N - j)) / N by field_simp]
      rw [show ((N : ℝ) - k) * ((j : ℝ) / N) = ((N - k) * j) / N by field_simp]
      apply div_le_div_of_nonneg_right _ hNr.le
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      have : (j : ℝ) ≤ N := by exact_mod_cast hjN
      nlinarith
    have := mul_le_mul_of_nonneg_left hcmp (btnn k)
    rw [← hr] at this
    exact le_of_mul_le_mul_right this hpos
  have upall : ∀ d k, k + d = j → bt N p k ≤ bt N p j := by
    intro d
    induction d with
    | zero => intro k hk; rw [← hk, add_zero]
    | succ d ih => intro k hk; exact (up k (by omega)).trans (ih (k + 1) (by omega))
  have downall : ∀ d, j + d ≤ N → bt N p (j + d) ≤ bt N p j := by
    intro d
    induction d with
    | zero => intro _; rw [add_zero]
    | succ d ih => intro hd; exact (down (j + d) (by omega) (by omega)).trans (ih (by omega))
  rcases le_or_gt k j with hkj | hkj
  · exact upall (j - k) k (by omega)
  · have := downall (k - j) (by omega)
    rwa [show j + (k - j) = k by omega] at this

theorem bt_sum (N : ℕ) (p : ℝ) : ∑ k ∈ range (N + 1), bt N p k = 1 := by
  have := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bt; ring

theorem one_le_mode (N j : ℕ) (hjN : j ≤ N) (hN : 0 < N) :
    1 ≤ ((N : ℝ) + 1) * bt N ((j : ℝ) / N) j := by
  calc (1 : ℝ) = ∑ k ∈ range (N + 1), bt N ((j : ℝ) / N) k := (bt_sum N _).symm
    _ ≤ ∑ _k ∈ range (N + 1), bt N ((j : ℝ) / N) j :=
        Finset.sum_le_sum fun k hk => bt_le_mode N j hjN hN k (by simpa [Nat.lt_succ_iff] using hk)
    _ = ((N : ℝ) + 1) * bt N ((j : ℝ) / N) j := by simp

theorem rg_card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = numPairs n := by
  unfold offDiagPairs numPairs
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

theorem rg_arcSets_eq (n j : ℕ) :
    arcSetsOfSize n j = ↑((offDiagPairs n).powersetCard j) := by
  ext S; simp [arcSetsOfSize, Finset.mem_powersetCard]

theorem uniform_le_D (n j : ℕ) (hj : j ≤ numPairs n) (hN : 0 < numPairs n)
    (P : Finset (Fin n × Fin n) → Prop) [DecidablePred P] :
    uniformOn (arcSetsOfSize n j) {S | P S} ≤
      ENNReal.ofReal (((numPairs n : ℝ) + 1) *
        Ex ((j : ℝ) / numPairs n) (offDiagPairs n) (fun S => if P S then 1 else 0)) := by
  classical
  set O := offDiagPairs n
  set N := numPairs n
  set p : ℝ := (j : ℝ) / N with hp
  have hOc : O.card = N := rg_card_offDiagPairs n
  set T := O.powersetCard j
  rw [rg_arcSets_eq]
  have hmeas : MeasurableSet (↑T : Set (Finset (Fin n × Fin n))) :=
    (Set.to_countable _).measurableSet
  have hset : (↑T : Set (Finset (Fin n × Fin n))) ∩ {S | P S} = ↑(T.filter P) := by
    ext S; simp
  have hre : uniformOn (↑T : Set (Finset (Fin n × Fin n))) {S | P S} =
      uniformOn (↑T : Set (Finset (Fin n × Fin n))) ↑(T.filter P) := by
    rw [uniformOn, ← cond_inter_self hmeas, hset]
  rw [hre, uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  rw [Finset.card_powersetCard, hOc]
  have hNj : 0 < N.choose j := Nat.choose_pos hj
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hNj)]
  apply ENNReal.ofReal_le_ofReal
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hj
  have h1p : 0 ≤ 1 - p := by linarith
  -- lower bound for the Bernoulli expectation
  have hEx : ((T.filter P).card : ℝ) * (p ^ j * (1 - p) ^ (N - j)) ≤
      Ex p O (fun S => if P S then 1 else 0) := by
    unfold Ex
    have hsub : T.filter P ⊆ O.powerset := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact Finset.mem_powerset.2 hS.1.1
    calc ((T.filter P).card : ℝ) * (p ^ j * (1 - p) ^ (N - j))
        = ∑ S ∈ T.filter P, bw p O S * (if P S then 1 else 0) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rw [if_pos hS.2]; unfold bw; rw [hS.1.2, hOc]; simp
      _ ≤ ∑ S ∈ O.powerset, bw p O S * (if P S then 1 else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro S _ _
          unfold bw
          split_ifs <;> positivity
  have hmode := one_le_mode N j hj hN
  unfold bt at hmode
  rw [← hp] at hmode
  have hc : (0 : ℝ) < N.choose j := by exact_mod_cast hNj
  rw [div_le_iff₀ hc]
  have hF : (0 : ℝ) ≤ (T.filter P).card := by positivity
  calc ((T.filter P).card : ℝ) = (T.filter P).card * 1 := by ring
    _ ≤ (T.filter P).card * (((N : ℝ) + 1) * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j))) :=
        mul_le_mul_of_nonneg_left hmode hF
    _ = ((N : ℝ) + 1) * (((T.filter P).card : ℝ) * (p ^ j * (1 - p) ^ (N - j))) * N.choose j := by
        ring
    _ ≤ ((N : ℝ) + 1) * Ex p O (fun S => if P S then 1 else 0) * N.choose j := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        exact mul_le_mul_of_nonneg_left hEx (by positivity)

theorem gnm_le_uniform (n : ℕ) (C : ℝ) (hC : 0 < C) (j : ℕ) (A : Set (Finset (Fin n × Fin n))) :
    gnm n C j (A ×ˢ Set.univ) ≤ uniformOn (arcSetsOfSize n j) A := by
  unfold gnm
  have : ∀ i : Fin n × Fin n, IsProbabilityMeasure (unifIco C) := fun _ => by
    unfold unifIco
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ico]; simp [hC]
    · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hpi : IsProbabilityMeasure (Measure.pi fun _ : Fin n × Fin n => unifIco C) := by
    haveI := this; infer_instance
  rw [Measure.prod_prod, measure_univ, mul_one]

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

open Finset

section G

variable {β : Type*} [DecidableEq β] [Fintype β]

theorem mem_nxt (S : Finset (β × β)) (V F : Finset β) (y : β) :
    y ∈ nxt S V F ↔ y ∉ V ∧ ∃ x ∈ F, (x, y) ∈ S := by
  unfold nxt layer; rw [Finset.mem_filter, Finset.mem_compl]

theorem nxt_congr (S S' : Finset (β × β)) (V F : Finset β)
    (h : ∀ x ∈ F, ∀ y, y ∉ V → ((x, y) ∈ S ↔ (x, y) ∈ S')) : nxt S V F = nxt S' V F := by
  ext y
  rw [mem_nxt, mem_nxt]
  constructor
  · rintro ⟨hy, x, hx, h'⟩; exact ⟨hy, x, hx, (h x hx y hy).1 h'⟩
  · rintro ⟨hy, x, hx, h'⟩; exact ⟨hy, x, hx, (h x hx y hy).2 h'⟩

def Vs (T : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) : Finset β := (bfs T st k).1
def Fs (T : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) : Finset β := (bfs T st k).2

variable (T : Finset (β × β)) (st : Finset β × Finset β)

theorem Vs_zero : Vs T st 0 = st.1 := rfl
theorem Fs_zero : Fs T st 0 = st.2 := rfl

theorem Vs_succ (k : ℕ) : Vs T st (k + 1) = Vs T st k ∪ Fs T st (k + 1) := by
  unfold Vs Fs; rw [bfs_succ']; rfl

theorem Fs_succ (k : ℕ) : Fs T st (k + 1) = nxt T (Vs T st k) (Fs T st k) := by
  unfold Vs Fs; rw [bfs_succ']; rfl

theorem Vs_mono_succ (k : ℕ) : Vs T st k ⊆ Vs T st (k + 1) := by
  rw [Vs_succ]; exact Finset.subset_union_left

theorem Vs_mono {i j : ℕ} (h : i ≤ j) : Vs T st i ⊆ Vs T st j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (Vs_mono_succ T st j)
    · rw [le_antisymm h h']

theorem V0_sub (k : ℕ) : st.1 ⊆ Vs T st k := Vs_mono T st (Nat.zero_le k)

theorem Fs_sub (h : st.2 ⊆ st.1) (k : ℕ) : Fs T st k ⊆ Vs T st k := by
  cases k with
  | zero => exact h
  | succ k => rw [Vs_succ]; exact Finset.subset_union_right

theorem Fs_disj (k : ℕ) : Disjoint (Fs T st (k + 1)) (Vs T st k) := by
  rw [Finset.disjoint_left]
  intro x hx hV
  rw [Fs_succ, mem_nxt] at hx
  exact hx.1 hV

theorem Fs_disj0 (k : ℕ) : Disjoint (Fs T st (k + 1)) st.1 :=
  (Fs_disj T st k).mono_right (V0_sub T st k)

theorem Fs_dead (k : ℕ) (x : β) (hx : x ∈ Fs T st k) : x ∉ st.1 \ st.2 := by
  cases k with
  | zero => intro h; exact (Finset.mem_sdiff.1 h).2 hx
  | succ k =>
    intro h
    exact Finset.disjoint_left.1 (Fs_disj0 T st k) hx (Finset.mem_sdiff.1 h).1

theorem mem_Vs_cases (h : st.2 ⊆ st.1) (x : β) (i : ℕ) (hx : x ∈ Vs T st i)
    (hd : x ∉ st.1 \ st.2) : ∃ k ≤ i, x ∈ Fs T st k := by
  induction i with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [Vs_zero] at hx
    by_contra hF
    exact hd (Finset.mem_sdiff.2 ⟨hx, hF⟩)
  | succ i ih =>
    rw [Vs_succ] at hx
    rcases Finset.mem_union.1 hx with h' | h'
    · obtain ⟨k, hk, hk'⟩ := ih h'; exact ⟨k, by omega, hk'⟩
    · exact ⟨i + 1, le_rfl, h'⟩

theorem step_mem (k : ℕ) (x y : β) (hx : x ∈ Fs T st k) (hxy : (x, y) ∈ T) :
    y ∈ Vs T st (k + 1) := by
  by_cases hy : y ∈ Vs T st k
  · exact Vs_mono_succ T st k hy
  · rw [Vs_succ, Fs_succ]
    apply Finset.mem_union_right
    exact (mem_nxt _ _ _ _).2 ⟨hy, x, hx, hxy⟩

theorem closure (h : st.2 ⊆ st.1) (i : ℕ) (x y : β) (hx : x ∈ Vs T st i)
    (hd : x ∉ st.1 \ st.2) (hxy : (x, y) ∈ T) : y ∈ Vs T st (i + 1) := by
  obtain ⟨k, hk, hk'⟩ := mem_Vs_cases T st h x i hx hd
  exact Vs_mono T st (by omega) (step_mem T st k x y hk' hxy)

theorem stable (k : ℕ) (hk : Fs T st k = ∅) (j : ℕ) :
    Vs T st (k + j) = Vs T st k ∧ Fs T st (k + j) = ∅ := by
  induction j with
  | zero => exact ⟨rfl, hk⟩
  | succ j ih =>
    have hF : Fs T st (k + j + 1) = ∅ := by
      rw [Fs_succ, ih.2]; unfold nxt layer; simp
    refine ⟨?_, hF⟩
    rw [← add_assoc, Vs_succ, hF, Finset.union_empty, ih.1]

theorem Vs_card_le (M : ℕ) (k : ℕ) (hM : ∀ i, 1 ≤ i → i ≤ k → (Fs T st i).card ≤ M) :
    (Vs T st k).card ≤ st.1.card + k * M := by
  induction k with
  | zero => simp [Vs_zero]
  | succ k ih =>
    rw [Vs_succ]
    have h1 := Finset.card_union_le (Vs T st k) (Fs T st (k + 1))
    have h2 := ih (fun i hi hik => hM i hi (by omega))
    have h3 := hM (k + 1) (by omega) le_rfl
    nlinarith

theorem bfs_stop_local (T' : Finset (β × β)) (t : ℕ)
    (hag : ∀ k < t, ∀ x ∈ Fs T st k, ∀ y, y ∉ st.1 → ((x, y) ∈ T ↔ (x, y) ∈ T')) :
    ∀ k ≤ t, bfs T st k = bfs T' st k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [bfs_succ', bfs_succ', ← ih (by omega)]
    unfold bfsStep
    have : nxt T (bfs T st k).1 (bfs T st k).2 = nxt T' (bfs T st k).1 (bfs T st k).2 := by
      apply nxt_congr
      intro x hx y hy
      exact hag k (by omega) x hx y (fun h => hy (V0_sub T st k h))
    rw [this]

end G


section SRsec

variable {β : Type*} [DecidableEq β]

def SR (T : Finset (β × β)) (A : Finset β) : ℕ → β → β → Prop
  | 0, x, y => x = y ∧ x ∉ A
  | d + 1, x, y => (x = y ∧ x ∉ A) ∨ (x ∉ A ∧ ∃ z, (x, z) ∈ T ∧ SR T A d z y)

variable (T : Finset (β × β)) (A : Finset β)

theorem SR_refl (x : β) (hx : x ∉ A) (d : ℕ) : SR T A d x x := by
  cases d with
  | zero => exact ⟨rfl, hx⟩
  | succ d => exact Or.inl ⟨rfl, hx⟩

theorem SR_start : ∀ (d : ℕ) (x y : β), SR T A d x y → x ∉ A
  | 0, _, _, h => h.2
  | _ + 1, _, _, h => by rcases h with h | h; exact h.2; exact h.1

theorem SR_end : ∀ (d : ℕ) (x y : β), SR T A d x y → y ∉ A
  | 0, _, _, h => h.1 ▸ h.2
  | d + 1, _, _, h => by
    rcases h with h | ⟨_, z, _, h⟩
    · exact h.1 ▸ h.2
    · exact SR_end d z _ h

theorem SR_succ : ∀ (d : ℕ) (x y : β), SR T A d x y → SR T A (d + 1) x y
  | 0, _, _, h => Or.inl h
  | d + 1, x, y, h => by
    rcases h with h | ⟨hx, z, hz, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hx, z, hz, SR_succ d z y h⟩

theorem SR_mono (d d' : ℕ) (x y : β) (h : SR T A d x y) (hd : d ≤ d') : SR T A d' x y := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction e with
  | zero => exact h
  | succ e ih => exact SR_succ T A _ x y ih

theorem SR_cons (d : ℕ) (x z y : β) (hx : x ∉ A) (hxz : (x, z) ∈ T) (h : SR T A d z y) :
    SR T A (d + 1) x y := Or.inr ⟨hx, z, hxz, h⟩

theorem SR_snoc : ∀ (d : ℕ) (x y z : β), SR T A d x y → (y, z) ∈ T → z ∉ A → SR T A (d + 1) x z
  | 0, x, y, z, h, hyz, hz => by
    obtain ⟨rfl, hx⟩ := h
    exact Or.inr ⟨hx, z, hyz, ⟨rfl, hz⟩⟩
  | d + 1, x, y, z, h, hyz, hz => by
    rcases h with ⟨rfl, hx⟩ | ⟨hx, w, hw, h⟩
    · exact Or.inr ⟨hx, z, hyz, SR_refl T A z hz _⟩
    · exact Or.inr ⟨hx, w, hw, SR_snoc d w y z h hyz hz⟩

theorem SR_trans : ∀ (d1 d2 : ℕ) (x y z : β), SR T A d1 x y → SR T A d2 y z → SR T A (d1 + d2) x z
  | 0, d2, x, y, z, h1, h2 => by
    obtain ⟨rfl, _⟩ := h1; rw [zero_add]; exact h2
  | d1 + 1, d2, x, y, z, h1, h2 => by
    rcases h1 with ⟨rfl, _⟩ | ⟨hx, w, hw, h⟩
    · exact SR_mono T A d2 _ x z h2 (by omega)
    · have := SR_trans d1 d2 w y z h h2
      rw [show d1 + 1 + d2 = (d1 + d2) + 1 by ring]
      exact SR_cons T A _ x w z hx hw this

theorem SR_anti (A' : Finset β) (hA : A' ⊆ A) : ∀ (d : ℕ) (x y : β), SR T A d x y → SR T A' d x y
  | 0, _, _, h => ⟨h.1, fun h' => h.2 (hA h')⟩
  | d + 1, x, y, h => by
    rcases h with h | ⟨hx, z, hz, h⟩
    · exact Or.inl ⟨h.1, fun h' => h.2 (hA h')⟩
    · exact Or.inr ⟨fun h' => hx (hA h'), z, hz, SR_anti A' hA d z y h⟩

theorem SR_exit (P : Finset β) : ∀ (d : ℕ) (x y : β), SR T ∅ d x y → y ∉ P →
    SR T P d x y ∨ ∃ a b, a ∈ P ∧ (a, b) ∈ T ∧ SR T P d b y
  | 0, x, y, h, hy => by
    obtain ⟨rfl, _⟩ := h; exact Or.inl ⟨rfl, hy⟩
  | d + 1, x, y, h, hy => by
    rcases h with ⟨rfl, _⟩ | ⟨_, z, hz, h⟩
    · exact Or.inl (SR_refl T P x hy _)
    · rcases SR_exit P d z y h hy with h' | ⟨a, b, ha, hab, h'⟩
      · by_cases hx : x ∈ P
        · exact Or.inr ⟨x, z, hx, hz, SR_succ T P d z y h'⟩
        · exact Or.inl (SR_cons T P d x z y hx hz h')
      · exact Or.inr ⟨a, b, ha, hab, SR_succ T P d b y h'⟩

end SRsec

section Walks

variable {β : Type*} [DecidableEq β] [Fintype β]
variable (T : Finset (β × β)) (st : Finset β × Finset β)

theorem walk_closure (h : st.2 ⊆ st.1) : ∀ (d i : ℕ) (x y : β), x ∈ Vs T st i →
    SR T (st.1 \ st.2) d x y → y ∈ Vs T st (i + d)
  | 0, i, x, y, hx, hw => by obtain ⟨rfl, _⟩ := hw; simpa using hx
  | d + 1, i, x, y, hx, hw => by
    rcases hw with ⟨rfl, _⟩ | ⟨hd, z, hz, hw⟩
    · exact Vs_mono T st (by omega) hx
    · have hz' := closure T st h i x z hx hd hz
      have := walk_closure h d (i + 1) z y hz' hw
      rwa [show i + 1 + d = i + (d + 1) by ring] at this

theorem disc_walk (h : st.2 ⊆ st.1) : ∀ (k : ℕ) (y : β), y ∈ Vs T st k →
    y ∈ st.1 \ st.2 ∨ ∃ x ∈ st.2, SR T ∅ k x y
  | 0, y, hy => by
    rw [Vs_zero] at hy
    by_cases hF : y ∈ st.2
    · exact Or.inr ⟨y, hF, SR_refl T ∅ y (Finset.notMem_empty y) 0⟩
    · exact Or.inl (Finset.mem_sdiff.2 ⟨hy, hF⟩)
  | k + 1, y, hy => by
    rw [Vs_succ] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases disc_walk h k y hy with h' | ⟨x, hx, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨x, hx, SR_succ T ∅ k x y h'⟩
    · rw [Fs_succ, mem_nxt] at hy
      obtain ⟨_, x', hx', hxy⟩ := hy
      rcases disc_walk h k x' (Fs_sub T st h k hx') with h' | ⟨x, hx, h'⟩
      · exact absurd h' (Fs_dead T st k x' hx')
      · exact Or.inr ⟨x, hx, SR_snoc T ∅ k x x' y h' hxy (Finset.notMem_empty y)⟩

theorem disc_walk_rev (S : Finset (β × β)) (hTS : ∀ a b, (a, b) ∈ T → (b, a) ∈ S)
    (h : st.2 ⊆ st.1) : ∀ (k : ℕ) (y : β), y ∈ Vs T st k →
    y ∈ st.1 \ st.2 ∨ ∃ x ∈ st.2, SR S ∅ k y x
  | 0, y, hy => by
    rw [Vs_zero] at hy
    by_cases hF : y ∈ st.2
    · exact Or.inr ⟨y, hF, SR_refl S ∅ y (Finset.notMem_empty y) 0⟩
    · exact Or.inl (Finset.mem_sdiff.2 ⟨hy, hF⟩)
  | k + 1, y, hy => by
    rw [Vs_succ] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases disc_walk_rev S hTS h k y hy with h' | ⟨x, hx, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨x, hx, SR_succ S ∅ k y x h'⟩
    · rw [Fs_succ, mem_nxt] at hy
      obtain ⟨_, x', hx', hxy⟩ := hy
      rcases disc_walk_rev S hTS h k x' (Fs_sub T st h k hx') with h' | ⟨x, hx, h'⟩
      · exact absurd h' (Fs_dead T st k x' hx')
      · exact Or.inr ⟨x, hx, SR_cons S ∅ k y x' x (Finset.notMem_empty y) (hTS _ _ hxy) h'⟩

end Walks


section Rev

variable {β : Type*} [DecidableEq β]

def rev (S : Finset (β × β)) : Finset (β × β) := S.image Prod.swap

theorem mem_rev (S : Finset (β × β)) (a b : β) : (a, b) ∈ rev S ↔ (b, a) ∈ S := by
  unfold rev; simp

theorem SR_rev (A : Finset β) (S : Finset (β × β)) : ∀ (d : ℕ) (x y : β),
    SR S A d x y → SR (rev S) A d y x
  | 0, _, _, h => by obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
  | d + 1, x, y, h => by
    rcases h with ⟨rfl, hx⟩ | ⟨hx, z, hz, h⟩
    · exact SR_refl _ A x hx _
    · have := SR_rev A S d z y h
      exact SR_snoc (rev S) A d y z x this ((mem_rev S z x).2 hz) hx

end Rev

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

open Finset


def qz (p : ℝ) (z : ℕ) : ℝ := 1 - (1 - p) ^ z

def Pop (n : ℕ) (p : ℝ) (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun u z => Kb (qz p z) (n - u) (fun b => f (u + b) b)

def okM (M z : ℕ) : ℝ := if 0 < z ∧ z < M then 1 else 0

def fc (n M : ℕ) (p : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ z => okM M z
  | k + 1 => fun u z => okM M z * Pop n p (fc n M p k) u z

theorem fc_zero (n M : ℕ) (p : ℝ) (u z : ℕ) : fc n M p 0 u z = okM M z := rfl

theorem fc_succ (n M : ℕ) (p : ℝ) (k u z : ℕ) :
    fc n M p (k + 1) u z = okM M z * Kb (qz p z) (n - u) (fun b => fc n M p k (u + b) b) := rfl

def failB {β : Type*} [DecidableEq β] [Fintype β] (M : ℕ) (T : Finset (β × β))
    (st : Finset β × Finset β) (k : ℕ) : ℝ :=
  ∏ i ∈ range (k + 1), okM M (bfs T st i).2.card

theorem okM_nonneg (M z : ℕ) : 0 ≤ okM M z := by unfold okM; split_ifs <;> norm_num
theorem okM_le_one (M z : ℕ) : okM M z ≤ 1 := by unfold okM; split_ifs <;> norm_num

section LawG

variable {β : Type*} [DecidableEq β] [Fintype β]

theorem failB_succ (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) :
    failB M T st (k + 1) = okM M st.2.card * failB M T (bfsStep T st) k := by
  unfold failB
  rw [Finset.prod_range_succ', mul_comm]
  congr 1

theorem failB_zero (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β) :
    failB M T st 0 = okM M st.2.card := by
  unfold failB; simp [bfs]

theorem failB_congr (M : ℕ) (T T' : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ)
    (h : ∀ i ≤ k, bfs T st i = bfs T' st i) : failB M T st k = failB M T' st k := by
  unfold failB
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [h i (by simpa [Nat.lt_succ_iff] using hi)]

theorem failB_local (M k : ℕ) (V F : Finset β) (S S' : Finset (β × β))
    (h : ∀ x y, (x ∈ F ∨ x ∉ V) → ((x, y) ∈ S ↔ (x, y) ∈ S')) :
    failB M S (V, F) k = failB M S' (V, F) k :=
  failB_congr M S S' _ k fun i _ => bfs_local i V F S S' h

theorem failB_nonneg (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) :
    0 ≤ failB M T st k := Finset.prod_nonneg fun _ _ => okM_nonneg _ _

theorem failB_le_one (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) :
    failB M T st k ≤ 1 :=
  Finset.prod_le_one (fun _ _ => okM_nonneg _ _) fun _ _ => okM_le_one _ _

theorem failB_eq_one (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ)
    (h : ∀ i ≤ k, 0 < (bfs T st i).2.card ∧ (bfs T st i).2.card < M) : failB M T st k = 1 := by
  unfold failB
  refine Finset.prod_eq_one fun i hi => ?_
  unfold okM
  rw [if_pos (h i (by simpa [Nat.lt_succ_iff] using hi))]

end LawG

section ExLin

variable {α : Type*} [DecidableEq α]

theorem Ex_smul (p : ℝ) (O : Finset α) (c : ℝ) (h : Finset α → ℝ) :
    Ex p O (fun S => c * h S) = c * Ex p O h := by
  unfold Ex; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring

theorem Ex_add (p : ℝ) (O : Finset α) (h h' : Finset α → ℝ) :
    Ex p O (fun S => h S + h' S) = Ex p O h + Ex p O h' := by
  unfold Ex; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun S _ => by ring

theorem Ex_sum {ι : Type*} (p : ℝ) (O : Finset α) (I : Finset ι) (h : ι → Finset α → ℝ) :
    Ex p O (fun S => ∑ i ∈ I, h i S) = ∑ i ∈ I, Ex p O (h i) := by
  unfold Ex; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

theorem bw_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (O S : Finset α) : 0 ≤ bw p O S := by
  unfold bw; have : 0 ≤ 1 - p := by linarith
  positivity

theorem Ex_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (O : Finset α) (h : Finset α → ℝ)
    (hh : ∀ S ⊆ O, 0 ≤ h S) : 0 ≤ Ex p O h := by
  have := Ex_mono p hp0 hp1 O (fun _ => 0) h hh
  rwa [Ex_const] at this

theorem Ex_mul_local (p : ℝ) (O Z₁ Z₂ : Finset α) (h1O : Z₁ ⊆ O) (h2O : Z₂ ⊆ O)
    (hd : Disjoint Z₁ Z₂) (f g : Finset α → ℝ) (hf : ∀ S ⊆ O, f S = f (S ∩ Z₁))
    (hg : ∀ S ⊆ O, g S = g (S ∩ Z₂)) :
    Ex p O (fun S => f S * g S) = Ex p O f * Ex p O g := by
  have hZ : Z₁ ∪ Z₂ ⊆ O := Finset.union_subset h1O h2O
  have i1 : ∀ S, S ∩ (Z₁ ∪ Z₂) ∩ Z₁ = S ∩ Z₁ := by
    intro S; ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have i2 : ∀ S, S ∩ (Z₁ ∪ Z₂) ∩ Z₂ = S ∩ Z₂ := by
    intro S; ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have key0 : ∀ A ⊆ Z₁, ∀ B ⊆ Z₂, f (A ∪ B) * g (A ∪ B) = f A * g B := by
    intro A hA B hB
    have hAB : A ∪ B ⊆ O := Finset.union_subset (hA.trans h1O) (hB.trans h2O)
    have e1 : (A ∪ B) ∩ Z₁ = A := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hA]
      rw [Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_right hB).symm, Finset.union_empty]
    have e2 : (A ∪ B) ∩ Z₂ = B := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hB]
      rw [Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left hA), Finset.empty_union]
    rw [hf _ hAB, hg _ hAB, e1, e2]
  rw [Ex_local p O (Z₁ ∪ Z₂) hZ, Ex_split p Z₁ Z₂ hd, Ex_local p O Z₁ h1O f hf,
    Ex_local p O Z₂ h2O g hg]
  · have key : ∀ A ⊆ Z₁, Ex p Z₂ (fun B => f (A ∪ B) * g (A ∪ B)) = f A * Ex p Z₂ g := by
      intro A hA
      rw [← Ex_smul p Z₂ (f A) g]
      refine Ex_congr p Z₂ _ _ fun B hB => ?_
      exact key0 A hA B hB
    rw [Ex_congr p Z₁ _ (fun A => f A * Ex p Z₂ g) key, mul_comm, ← Ex_smul p Z₁ (Ex p Z₂ g) f]
    refine Ex_congr p Z₁ _ _ fun A _ => by ring
  · intro S hS
    have hS' : S ∩ (Z₁ ∪ Z₂) ⊆ O := Finset.inter_subset_left.trans hS
    calc f S * g S = f (S ∩ Z₁) * g (S ∩ Z₂) := by rw [← hf S hS, ← hg S hS]
      _ = f (S ∩ (Z₁ ∪ Z₂)) * g (S ∩ (Z₁ ∪ Z₂)) := by
        rw [hf (S ∩ (Z₁ ∪ Z₂)) hS', hg (S ∩ (Z₁ ∪ Z₂)) hS', i1, i2]

theorem Ex_noarc (p : ℝ) (O Z : Finset α) (hZ : Z ⊆ O) :
    Ex p O (fun S => if S ∩ Z = ∅ then 1 else 0) = (1 - p) ^ Z.card := by
  rw [Ex_local p O Z hZ]
  · rw [Ex_congr p Z _ (fun B => if B = ∅ then (1 : ℝ) else 0), Ex_ite_empty]
    · ring
    · intro S hS; rw [Finset.inter_eq_left.2 hS]
  · intro S _; rw [Finset.inter_assoc, Finset.inter_self]

end ExLin

section RevLaw

variable {β : Type*} [DecidableEq β] [Fintype β]

theorem rev_rev (S : Finset (β × β)) : rev (rev S) = S := by
  ext ⟨a, b⟩; rw [mem_rev, mem_rev]

theorem rev_card (S : Finset (β × β)) : (rev S).card = S.card := by
  unfold rev; exact Finset.card_image_of_injective _ Prod.swap_injective

theorem rev_offDiag : rev (univ : Finset β).offDiag = (univ : Finset β).offDiag := by
  ext ⟨a, b⟩; rw [mem_rev]; simp [eq_comm]

theorem rev_subset {S O : Finset (β × β)} (h : S ⊆ O) : rev S ⊆ rev O := by
  intro ⟨a, b⟩ hx; rw [mem_rev] at hx ⊢; exact h hx

theorem Ex_rev (p : ℝ) (h : Finset (β × β) → ℝ) :
    Ex p (univ : Finset β).offDiag (fun S => h (rev S)) = Ex p (univ : Finset β).offDiag h := by
  unfold Ex
  set O := (univ : Finset β).offDiag
  refine Finset.sum_nbij' rev rev ?_ ?_ ?_ ?_ ?_
  · intro S hS; rw [Finset.mem_powerset] at hS ⊢
    have := rev_subset hS; rwa [rev_offDiag] at this
  · intro S hS; rw [Finset.mem_powerset] at hS ⊢
    have := rev_subset hS; rwa [rev_offDiag] at this
  · intro S _; exact rev_rev S
  · intro S _; exact rev_rev S
  · intro S _; unfold bw; rw [rev_card]

end RevLaw

section ChainLaw

variable {β : Type*} [DecidableEq β] [Fintype β]

theorem Ex_failB (M : ℕ) (p : ℝ) (k : ℕ) : ∀ V F : Finset β, F ⊆ V →
    Ex p (univ : Finset β).offDiag (fun S => failB M S (V, F) k) =
      fc (Fintype.card β) M p k V.card F.card := by
  induction k with
  | zero =>
    intro V F _
    simp_rw [failB_zero]
    rw [Ex_const]; rfl
  | succ k ih =>
    intro V F hFV
    simp_rw [failB_succ]
    rw [Ex_smul, fc_succ]
    congr 1
    set O : Finset (β × β) := (univ : Finset β).offDiag with hO
    set Z₁ : Finset (β × β) := F ×ˢ Vᶜ with hZ₁
    set Z₂ : Finset (β × β) := O.filter (fun e => e.1 ∉ V) with hZ₂
    have hZ₁O : Z₁ ⊆ O := by
      intro e he
      rw [Finset.mem_product] at he
      rw [hO, Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      intro h; exact (Finset.mem_compl.1 he.2) (h ▸ hFV he.1)
    have hZ₂O : Z₂ ⊆ O := Finset.filter_subset _ _
    have hdis : Disjoint Z₁ Z₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.1 h2).2 (hFV (Finset.mem_product.1 h1).1)
    have memZ₂ : ∀ S ⊆ O, ∀ x y, x ∉ V → ((x, y) ∈ S ↔ (x, y) ∈ S ∩ Z₂) := by
      intro S hS x y hx
      constructor
      · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_filter.2 ⟨hS h, hx⟩⟩
      · intro h; exact (Finset.mem_inter.1 h).1
    unfold bfsStep
    simp only
    rw [Ex_local p O (Z₁ ∪ Z₂) (Finset.union_subset hZ₁O hZ₂O)]
    swap
    · intro S hS
      have hn : nxt S V F = nxt (S ∩ (Z₁ ∪ Z₂)) V F := by
        apply nxt_congr
        intro x hx y hy
        constructor
        · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_union_left _
            (Finset.mem_product.2 ⟨hx, Finset.mem_compl.2 hy⟩)⟩
        · intro h; exact (Finset.mem_inter.1 h).1
      rw [← hn]
      rw [failB_local M k _ _ S (S ∩ (Z₁ ∪ Z₂))]
      intro x y hx
      have hxV : x ∉ V := by
        rcases hx with hx | hx
        · exact Finset.mem_compl.1 (nxt_subset_compl S V F hx)
        · intro h; exact hx (Finset.mem_union_left _ h)
      constructor
      · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hS h, hxV⟩)⟩
      · intro h; exact (Finset.mem_inter.1 h).1
    rw [Ex_split p Z₁ Z₂ hdis]
    have inner : ∀ A ⊆ Z₁, Ex p Z₂ (fun B =>
        failB M (A ∪ B) (V ∪ nxt (A ∪ B) V F, nxt (A ∪ B) V F) k) =
        fc (Fintype.card β) M p k (V.card + (nxt A V F).card) (nxt A V F).card := by
      intro A hA
      have hNsub : nxt A V F ⊆ V ∪ nxt A V F := Finset.subset_union_right
      have hcard : (V ∪ nxt A V F).card = V.card + (nxt A V F).card := by
        rw [Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact Finset.mem_compl.1 (nxt_subset_compl A V F hx') hx
      rw [← hcard, ← ih _ _ hNsub]
      rw [Ex_local p O Z₂ hZ₂O (fun S => failB M S (V ∪ nxt A V F, nxt A V F) k)]
      · refine Ex_congr p Z₂ _ _ fun B hB => ?_
        have hn : nxt (A ∪ B) V F = nxt A V F := by
          apply nxt_congr
          intro x hx y _
          constructor
          · intro h
            rcases Finset.mem_union.1 h with h | h
            · exact h
            · exact absurd (hFV hx) (Finset.mem_filter.1 (hB h)).2
          · intro h; exact Finset.mem_union_left _ h
        rw [hn, failB_local M k _ _ (A ∪ B) B]
        intro x y hx
        have hxV : x ∉ V := by
          rcases hx with hx | hx
          · exact Finset.mem_compl.1 (nxt_subset_compl A V F hx)
          · intro h; exact hx (Finset.mem_union_left _ h)
        constructor
        · intro h
          rcases Finset.mem_union.1 h with h | h
          · exact absurd (hFV (Finset.mem_product.1 (hA h)).1) hxV
          · exact h
        · intro h; exact Finset.mem_union_right _ h
      · intro S hS
        rw [failB_local M k _ _ S (S ∩ Z₂)]
        intro x y hx
        have hxV : x ∉ V := by
          rcases hx with hx | hx
          · exact Finset.mem_compl.1 (nxt_subset_compl A V F hx)
          · intro h; exact hx (Finset.mem_union_left _ h)
        exact memZ₂ S hS x y hxV
    rw [Ex_congr p Z₁ _ (fun A => (fun b => fc (Fintype.card β) M p k (V.card + b) b)
      (layer F Vᶜ A).card)]
    · rw [hZ₁]
      refine (Ex_layer p F Vᶜ (fun b => fc (Fintype.card β) M p k (V.card + b) b)).trans ?_
      rw [Finset.card_compl]; rfl
    · intro A hA
      rw [inner A hA]
      rfl

end ChainLaw

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

namespace ChainPK

theorem one_sub_exp_neg_ge (x : ℝ) (hx : 0 ≤ x) : x * (1 - x) ≤ 1 - Real.exp (-x) := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith)
  have h3 : (1 + x)⁻¹ ≤ 1 - x * (1 - x) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]
  linarith

theorem qz_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ) : 0 ≤ qz p z := by
  unfold qz
  have : (1 - p) ^ z ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

theorem qz_le_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ) : qz p z ≤ 1 := by
  unfold qz
  have : 0 ≤ (1 - p) ^ z := pow_nonneg (by linarith) _
  linarith

theorem Kb_exp_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (μ : ℝ)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ m * q) :
    Kb q m (fun b => Real.exp (-x * b)) ≤ Real.exp (-μ * (x * (1 - x))) := by
  have e1 : (fun b : ℕ => Real.exp (-x * b)) = fun b : ℕ => (Real.exp (-x)) ^ b := by
    funext b; rw [← Real.exp_nat_mul]; ring_nf
  rw [e1, Kb_pow]
  have hy0 : 0 ≤ 1 - Real.exp (-x) := by
    have := Real.exp_le_one_iff.2 (by linarith : -x ≤ 0); linarith
  have hb0 : 0 ≤ 1 - q + q * Real.exp (-x) := by
    have := Real.exp_pos (-x); nlinarith
  have hb : 1 - q + q * Real.exp (-x) ≤ Real.exp (-(q * (1 - Real.exp (-x)))) := by
    have := Real.add_one_le_exp (-(q * (1 - Real.exp (-x)))); linarith
  calc (1 - q + q * Real.exp (-x)) ^ m ≤ (Real.exp (-(q * (1 - Real.exp (-x))))) ^ m :=
        pow_le_pow_left₀ hb0 hb m
    _ = Real.exp (-(m * q) * (1 - Real.exp (-x))) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-μ * (x * (1 - x))) := by
        apply Real.exp_le_exp.2
        have h1 := one_sub_exp_neg_ge x hx
        have hmq : 0 ≤ (m : ℝ) * q := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hμ0, mul_le_mul_of_nonneg_right hμ hy0]

noncomputable def hp (M T : ℕ) (ε ω : ℝ) (k z : ℕ) : ℝ :=
  if (z : ℝ) < ω then min 1 (Real.exp ((ε / 16) * (ω - z) - (ε ^ 2 / 128) * ((k : ℝ) - T)))
  else if (1 + ε / 4) ^ k * (z : ℝ) < M then 1 else 0

theorem hp_nonneg (M T : ℕ) (ε ω : ℝ) (k z : ℕ) : 0 ≤ hp M T ε ω k z := by
  unfold hp; split_ifs
  · exact le_min zero_le_one (Real.exp_pos _).le
  · norm_num
  · norm_num

theorem hp_le_one (M T : ℕ) (ε ω : ℝ) (k z : ℕ) : hp M T ε ω k z ≤ 1 := by
  unfold hp; split_ifs
  · exact min_le_left _ _
  · norm_num
  · norm_num

theorem fc_eq_zero_of_ge (n M : ℕ) (p : ℝ) (k u z : ℕ) (hz : M ≤ z) : fc n M p k u z = 0 := by
  have : okM M z = 0 := by unfold okM; rw [if_neg (by omega)]
  cases k with
  | zero => rw [fc_zero, this]
  | succ k => rw [fc_succ, this, zero_mul]

theorem fc_nonneg (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k u z, 0 ≤ fc n M p k u z := by
  intro k
  induction k with
  | zero => intro u z; rw [fc_zero]; exact okM_nonneg _ _
  | succ k ih =>
    intro u z
    rw [fc_succ]
    apply mul_nonneg (okM_nonneg _ _)
    have := Kb_mono (qz p z) (qz_nonneg p hp0 hp1 z) (qz_le_one p hp0 hp1 z) (n - u)
      (fun _ => (0 : ℝ)) (fun b => fc n M p k (u + b) b) (fun b _ => ih _ _)
    rwa [Kb_const] at this

theorem step_hp (M T : ℕ) (ε ω : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hω : 1 ≤ ω)
    (hT : (M : ℝ) ≤ (1 + ε / 4) ^ T * ω) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m z k : ℕ)
    (hz1 : 1 ≤ z) (hμ : (1 + ε / 2) * z ≤ m * q) :
    Kb q m (fun b => hp M T ε ω k b) ≤
      Real.exp (-(ε ^ 2 / 128) * ω) + hp M T ε ω (k + 1) z := by
  set x : ℝ := ε / 16 with hxdef
  set c : ℝ := ε ^ 2 / 128 with hcdef
  set g : ℝ := 1 + ε / 4 with hgdef
  have hx0 : 0 ≤ x := by positivity
  have hg1 : 1 ≤ g := by rw [hgdef]; linarith
  have hz1r : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hmgf := Kb_exp_le q hq0 hq1 m x hx0 _ (by positivity) hμ
  have hKb1 : Kb q m (fun b => hp M T ε ω k b) ≤ 1 := by
    have := Kb_mono q hq0 hq1 m _ (fun _ => (1 : ℝ)) (fun b _ => hp_le_one M T ε ω k b)
    rwa [Kb_const] at this
  have hδ : 0 ≤ Real.exp (-c * ω) := (Real.exp_pos _).le
  by_cases hzω : (z : ℝ) < ω
  · by_cases hkT : k + 1 ≤ T
    · have : hp M T ε ω (k + 1) z = 1 := by
        unfold hp; rw [if_pos hzω]
        apply min_eq_left
        apply Real.one_le_exp
        have hkr : (k : ℝ) + 1 ≤ T := by exact_mod_cast hkT
        have hwz : 0 ≤ ω - z := by linarith
        push_cast
        nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ ε / 16) hwz,
          mul_nonneg (by positivity : (0:ℝ) ≤ ε ^ 2 / 128) (by linarith : (0:ℝ) ≤ T - (k + 1))]
      rw [this]; linarith
    · have hTk : (T : ℝ) ≤ k := by exact_mod_cast (by omega : T ≤ k)
      have hpt : ∀ b ≤ m, hp M T ε ω k b ≤
          Real.exp (x * ω - c * ((k : ℝ) - T)) * Real.exp (-x * b) := by
        intro b _
        rw [← Real.exp_add]
        unfold hp
        split_ifs with h1 h2
        · refine (min_le_right _ _).trans (le_of_eq ?_); congr 1; ring
        · exfalso
          have hb : ω ≤ (b : ℝ) := not_lt.1 h1
          have : (1 + ε / 4) ^ T * ω ≤ (1 + ε / 4) ^ k * b := by
            apply mul_le_mul (pow_le_pow_right₀ hg1 (by exact_mod_cast hTk)) hb (by linarith)
              (by positivity)
          linarith
        · exact (Real.exp_pos _).le
      have hK := Kb_mono q hq0 hq1 m _ _ hpt
      rw [Kb_smul] at hK
      have hK2 : Kb q m (fun b => hp M T ε ω k b) ≤
          Real.exp (x * (ω - z) - c * (((k + 1 : ℕ) : ℝ) - T)) := by
        refine hK.trans ?_
        calc Real.exp (x * ω - c * ((k : ℝ) - T)) * Kb q m (fun b => Real.exp (-x * b))
            ≤ Real.exp (x * ω - c * ((k : ℝ) - T)) * Real.exp (-((1 + ε / 2) * z) * (x * (1 - x))) :=
              mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
          _ = Real.exp (x * ω - c * ((k : ℝ) - T) + (-((1 + ε / 2) * z) * (x * (1 - x)))) := by
              rw [Real.exp_add]
          _ ≤ _ := by
              apply Real.exp_le_exp.2
              push_cast
              rw [hxdef, hcdef]
              have hA : 13 * ε / 32 ≤ (1 + ε / 2) * (1 - ε / 16) - 1 := by nlinarith
              have hB : (ε / 16) * (13 * ε / 32) ≤ (ε / 16) * z * ((1 + ε / 2) * (1 - ε / 16) - 1) := by
                have h1 : (ε / 16) * (13 * ε / 32) ≤ (ε / 16) * ((1 + ε / 2) * (1 - ε / 16) - 1) :=
                  mul_le_mul_of_nonneg_left hA (by positivity)
                have h2 : 0 ≤ (ε / 16) * ((1 + ε / 2) * (1 - ε / 16) - 1) := by nlinarith
                nlinarith
              nlinarith
      have : hp M T ε ω (k + 1) z =
          min 1 (Real.exp (x * (ω - z) - c * (((k + 1 : ℕ) : ℝ) - T))) := by
        unfold hp; rw [if_pos hzω]
      rw [this]
      have := le_min hKb1 hK2
      linarith
  · have hzω' : ω ≤ (z : ℝ) := not_lt.1 hzω
    have hpt : ∀ b ≤ m, hp M T ε ω k b ≤
        Real.exp (x * g * z) * Real.exp (-x * b) + hp M T ε ω (k + 1) z := by
      intro b _
      have hh0 := hp_nonneg M T ε ω (k + 1) z
      by_cases hb : (b : ℝ) < g * z
      · have : 1 ≤ Real.exp (x * g * z) * Real.exp (-x * b) := by
          rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
        linarith [hp_le_one M T ε ω k b]
      · have hb' : g * z ≤ b := not_lt.1 hb
        have hbω : ¬ (b : ℝ) < ω := by
          have : (z : ℝ) ≤ g * z := by nlinarith
          linarith
        have he := (Real.exp_pos (x * g * z)).le
        have he2 := (Real.exp_pos (-x * b)).le
        have : hp M T ε ω k b ≤ hp M T ε ω (k + 1) z := by
          unfold hp
          rw [if_neg hbω, if_neg hzω]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            calc (1 + ε / 4) ^ (k + 1) * (z : ℝ) = (1 + ε / 4) ^ k * (g * z) := by
                  rw [pow_succ, hgdef]; ring
              _ ≤ (1 + ε / 4) ^ k * b := mul_le_mul_of_nonneg_left hb' (by positivity)
              _ < M := h1
          · norm_num
          · norm_num
        nlinarith [mul_nonneg he he2]
    have hK := Kb_mono q hq0 hq1 m _ _ hpt
    rw [Kb_add, Kb_const, Kb_smul] at hK
    refine hK.trans (add_le_add ?_ (le_refl _))
    calc Real.exp (x * g * z) * Kb q m (fun b => Real.exp (-x * b))
        ≤ Real.exp (x * g * z) * Real.exp (-((1 + ε / 2) * z) * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (x * g * z + -((1 + ε / 2) * z) * (x * (1 - x))) := by rw [Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          rw [hxdef, hcdef, hgdef]
          have hA : 5 * ε / 32 ≤ (1 + ε / 2) * (1 - ε / 16) - (1 + ε / 4) := by nlinarith
          have hz0 : (0 : ℝ) ≤ z := by linarith
          have h1 : (ε / 16) * (5 * ε / 32) * z ≤
              (ε / 16) * ((1 + ε / 2) * (1 - ε / 16) - (1 + ε / 4)) * z := by
            apply mul_le_mul_of_nonneg_right _ hz0
            exact mul_le_mul_of_nonneg_left hA (by positivity)
          have h2 : ε ^ 2 / 128 * ω ≤ (ε / 16) * (5 * ε / 32) * z := by
            have : 0 ≤ ε ^ 2 := sq_nonneg ε
            nlinarith
          nlinarith

theorem chain_pot (n M Umax T : ℕ) (p ε ω : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : ∀ u z : ℕ, u ≤ Umax → 1 ≤ z → z < M → (1 + ε / 2) * z ≤ ((n - u : ℕ) : ℝ) * qz p z)
    (hω : 1 ≤ ω) (hT : (M : ℝ) ≤ (1 + ε / 4) ^ T * ω) :
    ∀ k u z : ℕ, u + k * M ≤ Umax →
      fc n M p k u z ≤ k * Real.exp (-(ε ^ 2 / 128) * ω) + hp M T ε ω k z := by
  intro k
  induction k with
  | zero =>
    intro u z _
    rw [fc_zero]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    unfold okM
    split_ifs with h1
    · unfold hp
      split_ifs with h2 h3
      · apply le_min le_rfl
        apply Real.one_le_exp
        have : (z : ℝ) ≤ ω := h2.le
        have : (0 : ℝ) ≤ T := by positivity
        nlinarith
      · exact le_rfl
      · exfalso; apply h3; simp only [pow_zero, one_mul]; exact_mod_cast h1.2
    · exact hp_nonneg M T ε ω 0 z
  | succ k ih =>
    intro u z hu
    rw [fc_succ]
    have hδ : 0 ≤ Real.exp (-(ε ^ 2 / 128) * ω) := (Real.exp_pos _).le
    by_cases hz : 0 < z ∧ z < M
    · have hok : okM M z = 1 := by unfold okM; rw [if_pos hz]
      rw [hok, one_mul]
      have hq0 := qz_nonneg p hp0 hp1 z
      have hq1 := qz_le_one p hp0 hp1 z
      have h1 : Kb (qz p z) (n - u) (fun b => fc n M p k (u + b) b) ≤
          Kb (qz p z) (n - u) (fun b => k * Real.exp (-(ε ^ 2 / 128) * ω) + hp M T ε ω k b) := by
        apply Kb_mono _ hq0 hq1
        intro b _
        by_cases hb : b < M
        · apply ih
          have : (k + 1) * M = k * M + M := by ring
          omega
        · rw [fc_eq_zero_of_ge n M p k _ b (by omega)]
          have := hp_nonneg M T ε ω k b
          positivity
      rw [Kb_add, Kb_const] at h1
      have hu' : u ≤ Umax := by
        have : 0 ≤ (k + 1) * M := Nat.zero_le _
        omega
      have h2 := step_hp M T ε ω hε0 hε1 hω hT (qz p z) hq0 hq1 (n - u) z k hz.1
        (hmean u z hu' hz.1 hz.2)
      push_cast
      linarith
    · have hok : okM M z = 0 := by unfold okM; rw [if_neg hz]
      rw [hok, zero_mul]
      have := hp_nonneg M T ε ω (k + 1) z
      positivity

end ChainPK

theorem chain_bound (n M Umax T : ℕ) (p ε ω : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : ∀ u z : ℕ, u ≤ Umax → 1 ≤ z → z < M → (1 + ε / 2) * z ≤ ((n - u : ℕ) : ℝ) * qz p z)
    (hω : 1 ≤ ω) (hT : (M : ℝ) ≤ (1 + ε / 4) ^ T * ω) :
    ∀ k u : ℕ, u + k * M ≤ Umax →
      fc n M p k u 1 ≤ k * Real.exp (-(ε ^ 2 / 128) * ω) +
        Real.exp ((ε / 16) * (ω - 1) - (ε ^ 2 / 128) * ((k : ℝ) - T)) := by
  intro k u hu
  have h := ChainPK.chain_pot n M Umax T p ε ω hε0 hε1 hp0 hp1 hmean hω hT k u 1 hu
  refine h.trans (add_le_add (le_refl _) ?_)
  unfold ChainPK.hp
  push_cast
  split_ifs with h1 h2
  · exact min_le_right _ _
  · have hω1 : ω = 1 := le_antisymm (not_lt.1 h1) hω
    apply Real.one_le_exp
    rw [hω1]
    have hkT : k < T := by
      by_contra hc
      push Not at hc
      have : (1 + ε / 4) ^ T ≤ (1 + ε / 4) ^ k :=
        pow_le_pow_right₀ (by linarith) hc
      rw [hω1, mul_one] at hT
      rw [mul_one] at h2
      linarith
    have : (k : ℝ) < T := by exact_mod_cast hkT
    nlinarith
  · exact (Real.exp_pos _).le

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

open Finset

section SE

variable {β : Type*} [DecidableEq β] [Fintype β]

def StopEv (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β) (s : ℕ) (Q F : Finset β) : Prop :=
  Vs T st s = Q ∧ Fs T st (s + 1) = F ∧
    (∀ i ≤ s, 0 < (Fs T st i).card ∧ (Fs T st i).card < M) ∧ M ≤ F.card

theorem stop_unique (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β) (s s' : ℕ)
    (Q Q' F F' : Finset β) (h : StopEv M T st s Q F) (h' : StopEv M T st s' Q' F') :
    s = s' ∧ Q = Q' ∧ F = F' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  have hss : s = s' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := (h3' (s + 1) hlt).2; rw [h2] at this; omega
    · have := (h3 (s' + 1) hlt).2; rw [h2'] at this; omega
  subst hss
  exact ⟨rfl, h1.symm.trans h1', h2.symm.trans h2'⟩

theorem stop_local (M : ℕ) (T T' : Finset (β × β)) (st : Finset β × Finset β)
    (hst : st.2 ⊆ st.1) (s : ℕ) (Q F : Finset β)
    (hag : ∀ x ∈ Q, x ∉ st.1 \ st.2 → ∀ y, y ∉ st.1 → ((x, y) ∈ T ↔ (x, y) ∈ T')) :
    StopEv M T st s Q F → StopEv M T' st s Q F := by
  intro h
  have hb : ∀ k ≤ s + 1, bfs T st k = bfs T' st k := by
    apply bfs_stop_local T st T' (s + 1)
    intro k hk x hx y hy
    apply hag x _ (Fs_dead T st k x hx) y hy
    rw [← h.1]; exact Vs_mono T st (by omega) (Fs_sub T st hst k hx)
  have hV : ∀ k ≤ s + 1, Vs T st k = Vs T' st k := fun k hk => by unfold Vs; rw [hb k hk]
  have hF : ∀ k ≤ s + 1, Fs T st k = Fs T' st k := fun k hk => by unfold Fs; rw [hb k hk]
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [← hV s (by omega)]; exact h1, by rw [← hF (s + 1) le_rfl]; exact h2,
    fun i hi => by rw [← hF i (by omega)]; exact h3 i hi, h4⟩

theorem stop_local_iff (M : ℕ) (T T' : Finset (β × β)) (st : Finset β × Finset β)
    (hst : st.2 ⊆ st.1) (s : ℕ) (Q F : Finset β)
    (hag : ∀ x ∈ Q, x ∉ st.1 \ st.2 → ∀ y, y ∉ st.1 → ((x, y) ∈ T ↔ (x, y) ∈ T')) :
    StopEv M T st s Q F ↔ StopEv M T' st s Q F :=
  ⟨stop_local M T T' st hst s Q F hag,
    stop_local M T' T st hst s Q F fun x hx hd y hy => (hag x hx hd y hy).symm⟩

theorem failB_stop_local (M : ℕ) (T T' : Finset (β × β)) (st : Finset β × Finset β) (L : ℕ)
    (hag : ∀ x, x ∉ st.1 \ st.2 → ∀ y, y ∉ st.1 → ((x, y) ∈ T ↔ (x, y) ∈ T')) :
    failB M T st L = failB M T' st L := by
  apply failB_congr
  apply bfs_stop_local T st T' L
  intro k _ x hx y hy
  exact hag x (Fs_dead T st k x hx) y hy

open Classical in
theorem sum_stop_le_one (M : ℕ) (T : Finset (β × β)) (st : Finset β × Finset β)
    (I : Finset (ℕ × Finset β × Finset β)) :
    ∑ i ∈ I, (if StopEv M T st i.1 i.2.1 i.2.2 then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : (I.filter fun i => StopEv M T st i.1 i.2.1 i.2.2).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    obtain ⟨h1, h2, h3⟩ := stop_unique M T st _ _ _ _ _ _ ha' hb'
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    simp only at h1 h2 h3
    rw [h1, h2, h3]
  exact_mod_cast this

end SE


section Loc

variable {α : Type*} [DecidableEq α]

theorem local_mono (O Z Z' : Finset α) (hZ : Z ⊆ Z') (f : Finset α → ℝ)
    (hf : ∀ S ⊆ O, f S = f (S ∩ Z)) : ∀ S ⊆ O, f S = f (S ∩ Z') := by
  intro S hS
  rw [hf S hS, hf (S ∩ Z') (Finset.inter_subset_left.trans hS), Finset.inter_assoc,
    Finset.inter_eq_right.2 hZ]

theorem local_mul (O Z : Finset α) (f g : Finset α → ℝ)
    (hf : ∀ S ⊆ O, f S = f (S ∩ Z)) (hg : ∀ S ⊆ O, g S = g (S ∩ Z)) :
    ∀ S ⊆ O, f S * g S = f (S ∩ Z) * g (S ∩ Z) := by
  intro S hS; rw [← hf S hS, ← hg S hS]

end Loc


section Det

variable {β : Type*} [DecidableEq β] [Fintype β]

theorem insert_sdiff_single (v : β) (P : Finset β) (hv : v ∉ P) : insert v P \ {v} = P := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h, h'⟩; exact absurd h h'; exact h
  · intro h; exact ⟨Or.inr h, fun e => hv (e ▸ h)⟩

theorem fwd_walk (S : Finset (β × β)) (u y : β) (k : ℕ) (hy : y ∈ Vs S ({u}, {u}) k) :
    SR S ∅ k u y := by
  rcases disc_walk S ({u}, {u}) le_rfl k y hy with h | ⟨x, hx, h⟩
  · simp at h
  · rwa [Finset.mem_singleton.1 hx] at h

theorem rev_walk (S : Finset (β × β)) (v : β) (P : Finset β) (hv : v ∉ P) (y : β) (k : ℕ)
    (hy : y ∈ Vs (rev S) (insert v P, {v}) k) (hyP : y ∉ P) : SR S ∅ k y v := by
  have hsub : ({v} : Finset β) ⊆ insert v P := by simp
  rcases disc_walk_rev (rev S) (insert v P, {v}) S (fun a b h => (mem_rev S a b).1 h) hsub k y hy
    with h | ⟨x, hx, h⟩
  · rw [insert_sdiff_single v P hv] at h; exact absurd h hyP
  · rw [Finset.mem_singleton.1 hx] at h; exact h

theorem det_cases (M L : ℕ) (hM : 2 ≤ M) (S : Finset (β × β)) (u v : β)
    (hreach : ∃ d, SR S ∅ d u v) (hfar : ¬ SR S ∅ (2 * L + 1) u v) :
    failB M S ({u}, {u}) L = 1 ∨
    ∃ s P F, s < L ∧ Disjoint F P ∧ v ∉ P ∧ P.card ≤ L * M + 1 ∧ M ≤ F.card ∧
      StopEv M S ({u}, {u}) s P F ∧
      (failB M (rev S) (insert v P, {v}) L = 1 ∨
        ∃ s' Q F', s' < L ∧ Disjoint F' Q ∧ Disjoint F Q ∧ Disjoint F F' ∧ M ≤ F'.card ∧
          StopEv M (rev S) (insert v P, {v}) s' Q F' ∧ S ∩ (F ×ˢ F') = ∅) := by
  classical
  obtain ⟨d, hd⟩ := hreach
  have far : ∀ m, m ≤ 2 * L + 1 → ¬ SR S ∅ m u v := fun m hm h =>
    hfar (SR_mono S ∅ m _ u v h hm)
  set stF : Finset β × Finset β := ({u}, {u}) with hstF
  by_cases hA : ∀ i ≤ L, 0 < (Fs S stF i).card ∧ (Fs S stF i).card < M
  · left; exact failB_eq_one M S stF L hA
  right
  push Not at hA
  have hex : ∃ i, i ≤ L ∧ (0 < (Fs S stF i).card → M ≤ (Fs S stF i).card) := by
    obtain ⟨i, hi, h⟩ := hA; exact ⟨i, hi, h⟩
  obtain ⟨i0, ⟨hi0L, hi0⟩, hmin0⟩ : ∃ i0, (i0 ≤ L ∧ (0 < (Fs S stF i0).card → M ≤ (Fs S stF i0).card))
      ∧ ∀ i < i0, ¬ (i ≤ L ∧ (0 < (Fs S stF i).card → M ≤ (Fs S stF i).card)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hmin : ∀ i < i0, 0 < (Fs S stF i).card ∧ (Fs S stF i).card < M := by
    intro i hi
    have := hmin0 i hi
    push Not at this
    exact this (by omega)
  -- exhaustion is impossible
  have hne : 0 < (Fs S stF i0).card := by
    by_contra h0
    have hF0 : Fs S stF i0 = ∅ := Finset.card_eq_zero.1 (by omega)
    have hsd : stF.1 \ stF.2 = ∅ := by simp [hstF]
    have hv := walk_closure S stF le_rfl d 0 u v (by simp [Vs_zero, hstF])
      (by rw [hsd]; exact hd)
    have hv' : v ∈ Vs S stF i0 := by
      rcases le_or_gt i0 (0 + d) with h | h
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
        rw [hj, (stable S stF i0 hF0 j).1] at hv; exact hv
      · exact Vs_mono S stF h.le hv
    exact far i0 (by omega) (fwd_walk S u v i0 hv')
  have hbig := hi0 hne
  -- i0 = s + 1
  have hi0pos : i0 ≠ 0 := by
    intro h; rw [h] at hbig; simp [Fs_zero, hstF] at hbig; omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0pos
  set P := Vs S stF s with hP
  set F := Fs S stF (s + 1) with hF
  have hsL : s < L := by omega
  have hstop : StopEv M S stF s P F := by
    refine ⟨rfl, rfl, fun i hi => hmin i (by omega), ?_⟩
    exact hbig
  have hdisj : Disjoint F P := Fs_disj S stF s
  have hvP : v ∉ P := fun h => far s (by omega) (fwd_walk S u v s h)
  have hPc : P.card ≤ L * M + 1 := by
    have := Vs_card_le S stF M s (fun i hi1 his => (hmin i (by omega)).2.le)
    simp [hstF] at this
    nlinarith
  refine ⟨s, P, F, hsL, hdisj, hvP, hPc, by exact hbig, hstop, ?_⟩
  -- forward reach facts
  have hFw : ∀ w ∈ F, SR S ∅ (s + 1) u w := fun w hw =>
    fwd_walk S u w (s + 1) (Fs_sub S stF le_rfl (s + 1) hw)
  have huP : u ∈ P := Vs_mono S stF (Nat.zero_le s) (by simp [Vs_zero, hstF])
  -- reverse search
  set stR : Finset β × Finset β := (insert v P, {v}) with hstR
  have hstRs : stR.2 ⊆ stR.1 := by simp [hstR]
  have hdead : stR.1 \ stR.2 = P := insert_sdiff_single v P hvP
  by_cases hB : ∀ i ≤ L, 0 < (Fs (rev S) stR i).card ∧ (Fs (rev S) stR i).card < M
  · left; exact failB_eq_one M (rev S) stR L hB
  right
  push Not at hB
  have hex' : ∃ i, i ≤ L ∧ (0 < (Fs (rev S) stR i).card → M ≤ (Fs (rev S) stR i).card) := by
    obtain ⟨i, hi, h⟩ := hB; exact ⟨i, hi, h⟩
  obtain ⟨i1, ⟨hi1L, hi1⟩, hmin1⟩ : ∃ i1, (i1 ≤ L ∧
      (0 < (Fs (rev S) stR i1).card → M ≤ (Fs (rev S) stR i1).card))
      ∧ ∀ i < i1, ¬ (i ≤ L ∧ (0 < (Fs (rev S) stR i).card → M ≤ (Fs (rev S) stR i).card)) :=
    ⟨Nat.find hex', Nat.find_spec hex', fun i hi => Nat.find_min hex' hi⟩
  have hmin' : ∀ i < i1, 0 < (Fs (rev S) stR i).card ∧ (Fs (rev S) stR i).card < M := by
    intro i hi
    have := hmin1 i hi
    push Not at this
    exact this (by omega)
  have hne' : 0 < (Fs (rev S) stR i1).card := by
    by_contra h0
    have hF0 : Fs (rev S) stR i1 = ∅ := Finset.card_eq_zero.1 (by omega)
    -- last exit from P
    rcases SR_exit S P d u v hd hvP with h | ⟨a, b, ha, hab, hbv⟩
    · exact SR_start S P d u v h huP
    · have hbF : b ∈ Vs S stF (s + 1) := by
        apply closure S stF le_rfl s a b ha (by simp [hstF]) hab
      have hub := fwd_walk S u b (s + 1) hbF
      have hbP : b ∉ P := SR_start S P d b v hbv
      have hrv := SR_rev P S d b v hbv
      have hb1 := walk_closure (rev S) stR hstRs d 0 v b (by simp [Vs_zero, hstR])
        (by rw [hdead]; exact hrv)
      have hb2 : b ∈ Vs (rev S) stR i1 := by
        rcases le_or_gt i1 (0 + d) with h | h
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
          rw [hj, (stable (rev S) stR i1 hF0 j).1] at hb1; exact hb1
        · exact Vs_mono (rev S) stR h.le hb1
      have hbv' := rev_walk S v P hvP b i1 hb2 hbP
      exact far _ (by omega) (SR_trans S ∅ _ _ u b v hub hbv')
  have hbig' := hi1 hne'
  have hi1pos : i1 ≠ 0 := by
    intro h; rw [h] at hbig'; simp [Fs_zero, hstR] at hbig'; omega
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi1pos
  set Q := Vs (rev S) stR s' with hQ
  set F' := Fs (rev S) stR (s' + 1) with hF'
  have hstop' : StopEv M (rev S) stR s' Q F' := by
    refine ⟨rfl, rfl, fun i hi => hmin' i (by omega), ?_⟩
    exact hbig'
  have hFP : ∀ w ∈ F, w ∉ P := fun w hw hwP => Finset.disjoint_left.1 hdisj hw hwP
  refine ⟨s', Q, F', by omega, Fs_disj (rev S) stR s', ?_, ?_, by exact hbig',
    hstop', ?_⟩
  · rw [Finset.disjoint_left]
    intro w hwF hwQ
    have h1 := hFw w hwF
    have h2 := rev_walk S v P hvP w s' hwQ (hFP w hwF)
    exact far _ (by omega) (SR_trans S ∅ _ _ u w v h1 h2)
  · rw [Finset.disjoint_left]
    intro w hwF hwF'
    have h1 := hFw w hwF
    have h2 := rev_walk S v P hvP w (s' + 1)
      (Fs_sub (rev S) stR hstRs (s' + 1) hwF') (hFP w hwF)
    exact far _ (by omega) (SR_trans S ∅ _ _ u w v h1 h2)
  · rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨⟨a, b⟩, hab⟩
    rw [Finset.mem_inter, Finset.mem_product] at hab
    obtain ⟨habS, haF, hbF'⟩ := hab
    have h1 := hFw a haF
    have hbP : b ∉ P := by
      intro hb
      have : b ∈ stR.1 := by simp [hstR, hb]
      exact Finset.disjoint_left.1 (Fs_disj0 (rev S) stR s') hbF' this
    have h2 := rev_walk S v P hvP b (s' + 1) (Fs_sub (rev S) stR hstRs (s' + 1) hbF') hbP
    have h3 := SR_trans S ∅ _ _ u b v (SR_snoc S ∅ _ u a b h1 habS (Finset.notMem_empty b)) h2
    exact far _ (by omega) h3

end Det

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

open Finset

def BadPair {n : ℕ} (S : Finset (Fin n × Fin n)) (u v : Fin n) (D : ℕ) : Prop :=
  (∃ d, SR S ∅ d u v) ∧ ¬ SR S ∅ D u v

open Classical in
theorem pair_bound (n M L : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 2 ≤ M) (B : ℝ)
    (hB : ∀ u0 : ℕ, u0 ≤ L * M + 2 → fc n M p L u0 1 ≤ B) (u v : Fin n) (huv : u ≠ v) :
    Ex p (offDiagPairs n) (fun S => if BadPair S u v (2 * L + 1) then 1 else 0) ≤
      2 * B + (1 - p) ^ (M * M) := by
  classical
  set O := offDiagPairs n with hOdef
  have hO : O = (univ : Finset (Fin n)).offDiag := rfl
  have hp1' : 0 ≤ 1 - p := by linarith
  let stF : Finset (Fin n) × Finset (Fin n) := ({u}, {u})
  let stR : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun P => (insert v P, {v})
  let I3 : Finset (ℕ × Finset (Fin n) × Finset (Fin n)) := (range L) ×ˢ (univ ×ˢ univ)
  let IF := I3.filter (fun i => Disjoint i.2.2 i.2.1 ∧ v ∉ i.2.1 ∧ i.2.1.card ≤ L * M + 1 ∧
    M ≤ i.2.2.card)
  let IR : Finset (Fin n) → Finset (ℕ × Finset (Fin n) × Finset (Fin n)) := fun F =>
    I3.filter (fun r => Disjoint r.2.2 r.2.1 ∧ Disjoint F r.2.1 ∧ Disjoint F r.2.2 ∧ M ≤ r.2.2.card)
  let fF : ℕ × Finset (Fin n) × Finset (Fin n) → Finset (Fin n × Fin n) → ℝ := fun i S =>
    if StopEv M S stF i.1 i.2.1 i.2.2 then 1 else 0
  let gR : Finset (Fin n) → Finset (Fin n × Fin n) → ℝ := fun P S => failB M (rev S) (stR P) L
  let fR : Finset (Fin n) → ℕ × Finset (Fin n) × Finset (Fin n) → Finset (Fin n × Fin n) → ℝ :=
    fun P r S => if StopEv M (rev S) (stR P) r.1 r.2.1 r.2.2 then 1 else 0
  let gN : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → ℝ := fun F F' S =>
    if S ∩ (F ×ˢ F') = ∅ then 1 else 0
  have fF0 : ∀ i S, 0 ≤ fF i S := fun i S => by simp only [fF]; split_ifs <;> norm_num
  have fR0 : ∀ P r S, 0 ≤ fR P r S := fun P r S => by simp only [fR]; split_ifs <;> norm_num
  have gN0 : ∀ F F' S, 0 ≤ gN F F' S := fun F F' S => by simp only [gN]; split_ifs <;> norm_num
  have gR0 : ∀ P S, 0 ≤ gR P S := fun P S => failB_nonneg _ _ _ _
  let RHS : Finset (Fin n × Fin n) → ℝ := fun S => failB M S stF L +
    (∑ i ∈ IF, fF i S * gR i.2.1 S + ∑ i ∈ IF, ∑ r ∈ IR i.2.2, fF i S * (fR i.2.1 r S * gN i.2.2 r.2.2 S))
  -- pointwise domination
  have hpt : ∀ S ⊆ O, (if BadPair S u v (2 * L + 1) then (1 : ℝ) else 0) ≤ RHS S := by
    intro S _
    have s1 : 0 ≤ ∑ i ∈ IF, fF i S * gR i.2.1 S :=
      Finset.sum_nonneg fun i _ => mul_nonneg (fF0 _ _) (gR0 _ _)
    have s2 : 0 ≤ ∑ i ∈ IF, ∑ r ∈ IR i.2.2, fF i S * (fR i.2.1 r S * gN i.2.2 r.2.2 S) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ =>
        mul_nonneg (fF0 _ _) (mul_nonneg (fR0 _ _ _) (gN0 _ _ _))
    have f0 := failB_nonneg M S stF L
    split_ifs with hbad
    swap
    · show 0 ≤ RHS S; simp only [RHS]; linarith
    obtain ⟨hreach, hfar⟩ := hbad
    rcases det_cases M L hM S u v hreach hfar with h | ⟨s, P, F, hsL, hdis, hvP, hPc, hFc, hst, h⟩
    · show 1 ≤ RHS S; simp only [RHS]; rw [h]; linarith
    have hiF : (s, P, F) ∈ IF := by
      simp only [IF, I3, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
        and_true]
      exact ⟨hsL, hdis, hvP, hPc, hFc⟩
    have hfF : fF (s, P, F) S = 1 := by simp only [fF]; rw [if_pos hst]
    rcases h with h | ⟨s', Q, F', hs'L, hd1, hd2, hd3, hF'c, hst', hna⟩
    · have : fF (s, P, F) S * gR P S ≤ ∑ i ∈ IF, fF i S * gR i.2.1 S :=
        Finset.single_le_sum (f := fun i => fF i S * gR i.2.1 S)
          (fun i _ => mul_nonneg (fF0 _ _) (gR0 _ _)) hiF
      have e : fF (s, P, F) S * gR P S = 1 := by rw [hfF]; simp only [gR, stR]; rw [h]; ring
      show 1 ≤ RHS S; simp only [RHS]; linarith
    · have hiR : (s', Q, F') ∈ IR F := by
        simp only [IR, I3, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true]
        exact ⟨hs'L, hd1, hd2, hd3, hF'c⟩
      have e : fF (s, P, F) S * (fR P (s', Q, F') S * gN F F' S) = 1 := by
        rw [hfF]; simp only [fR, gN, stR]; rw [if_pos hst', if_pos hna]; ring
      have t1 : fF (s, P, F) S * (fR P (s', Q, F') S * gN F F' S) ≤
          ∑ r ∈ IR F, fF (s, P, F) S * (fR P r S * gN F r.2.2 S) :=
        Finset.single_le_sum (f := fun r => fF (s, P, F) S * (fR P r S * gN F r.2.2 S))
          (fun r _ => mul_nonneg (fF0 _ _) (mul_nonneg (fR0 _ _ _) (gN0 _ _ _))) hiR
      have t2 : ∑ r ∈ IR F, fF (s, P, F) S * (fR P r S * gN F r.2.2 S) ≤
          ∑ i ∈ IF, ∑ r ∈ IR i.2.2, fF i S * (fR i.2.1 r S * gN i.2.2 r.2.2 S) :=
        Finset.single_le_sum (f := fun i => ∑ r ∈ IR i.2.2, fF i S * (fR i.2.1 r S * gN i.2.2 r.2.2 S))
          (fun i _ => Finset.sum_nonneg fun r _ =>
            mul_nonneg (fF0 _ _) (mul_nonneg (fR0 _ _ _) (gN0 _ _ _))) hiF
      show 1 ≤ RHS S; simp only [RHS]; linarith
  -- expectations
  have hEF : Ex p O (fun S => failB M S stF L) = fc n M p L 1 1 := by
    rw [hO, Ex_failB M p L {u} {u} le_rfl]; simp
  have hB0 : 0 ≤ B := by
    have := hB 1 (by omega)
    rw [← hEF] at this
    exact le_trans (Ex_nonneg p hp0 hp1 O _ fun S _ => failB_nonneg _ _ _ _) this
  have sumF : ∀ S, ∑ i ∈ IF, fF i S ≤ 1 := fun S => sum_stop_le_one M S stF IF
  have sumR : ∀ P F S, ∑ r ∈ IR F, fR P r S ≤ 1 := fun P F S => sum_stop_le_one M (rev S) (stR P) (IR F)
  have aF : ∑ i ∈ IF, Ex p O (fF i) ≤ 1 := by
    rw [← Ex_sum]
    calc Ex p O (fun S => ∑ i ∈ IF, fF i S) ≤ Ex p O (fun _ => 1) :=
          Ex_mono p hp0 hp1 O _ _ fun S _ => sumF S
      _ = 1 := Ex_const _ _ _
  have aR : ∀ P F, ∑ r ∈ IR F, Ex p O (fR P r) ≤ 1 := by
    intro P F
    rw [← Ex_sum]
    calc Ex p O (fun S => ∑ r ∈ IR F, fR P r S) ≤ Ex p O (fun _ => 1) :=
          Ex_mono p hp0 hp1 O _ _ fun S _ => sumR P F S
      _ = 1 := Ex_const _ _ _
  have aF0 : ∀ i, 0 ≤ Ex p O (fF i) := fun i => Ex_nonneg p hp0 hp1 O _ fun S _ => fF0 i S
  have aR0 : ∀ P r, 0 ≤ Ex p O (fR P r) := fun P r => Ex_nonneg p hp0 hp1 O _ fun S _ => fR0 P r S
  -- coordinate sets
  let Z1 : Finset (Fin n) → Finset (Fin n × Fin n) := fun P => O.filter (fun e => e.1 ∈ P)
  let ZR : Finset (Fin n) → Finset (Fin n × Fin n) := fun P => O.filter (fun e => e.1 ∉ P ∧ e.2 ∉ P)
  let Z2 : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) := fun P Q =>
    O.filter (fun e => e.2 ∈ Q ∧ e.2 ∉ P ∧ e.1 ∉ P)
  have locF : ∀ i : ℕ × Finset (Fin n) × Finset (Fin n), ∀ S ⊆ O, fF i S = fF i (S ∩ Z1 i.2.1) := by
    intro i S hS
    have hiff := stop_local_iff M S (S ∩ Z1 i.2.1) stF (by simp [stF]) i.1 i.2.1 i.2.2
      (fun x hx _ y _ => by
        constructor
        · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_filter.2 ⟨hS h, hx⟩⟩
        · intro h; exact (Finset.mem_inter.1 h).1)
    simp only [fF]
    by_cases h : StopEv M S stF i.1 i.2.1 i.2.2
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  have hdeadR : ∀ P : Finset (Fin n), v ∉ P → (stR P).1 \ (stR P).2 = P :=
    fun P hv => insert_sdiff_single v P hv
  have locR : ∀ P : Finset (Fin n), v ∉ P → ∀ S ⊆ O, gR P S = gR P (S ∩ ZR P) := by
    intro P hv S hS
    simp only [gR]
    apply failB_stop_local
    intro x hx y hy
    rw [hdeadR P hv] at hx
    have hyP : y ∉ P := fun h => hy (Finset.mem_insert_of_mem h)
    rw [mem_rev, mem_rev]
    constructor
    · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_filter.2 ⟨hS h, hyP, hx⟩⟩
    · intro h; exact (Finset.mem_inter.1 h).1
  have locR2 : ∀ (P : Finset (Fin n)), v ∉ P → ∀ r : ℕ × Finset (Fin n) × Finset (Fin n),
      ∀ S ⊆ O, fR P r S = fR P r (S ∩ Z2 P r.2.1) := by
    intro P hv r S hS
    have hiff := stop_local_iff M (rev S) (rev (S ∩ Z2 P r.2.1)) (stR P) (by simp [stR]) r.1 r.2.1 r.2.2
      (fun x hx hxd y hy => by
        rw [hdeadR P hv] at hxd
        have hyP : y ∉ P := fun h => hy (Finset.mem_insert_of_mem h)
        rw [mem_rev, mem_rev]
        constructor
        · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_filter.2 ⟨hS h, hx, hxd, hyP⟩⟩
        · intro h; exact (Finset.mem_inter.1 h).1)
    simp only [fR]
    by_cases h : StopEv M (rev S) (stR P) r.1 r.2.1 r.2.2
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  have locN : ∀ F F' : Finset (Fin n), ∀ S ⊆ O, gN F F' S = gN F F' (S ∩ (F ×ˢ F')) := by
    intro F F' S _; simp only [gN]; rw [Finset.inter_assoc, Finset.inter_self]
  -- term (b)
  have termB : ∀ i ∈ IF, Ex p O (fun S => fF i S * gR i.2.1 S) ≤ Ex p O (fF i) * B := by
    intro i hi
    simp only [IF, Finset.mem_filter] at hi
    obtain ⟨_, _, hv, hPc, _⟩ := hi
    rw [Ex_mul_local p O (Z1 i.2.1) (ZR i.2.1) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h1).2)
      (fF i) (gR i.2.1) (locF i) (locR i.2.1 hv)]
    apply mul_le_mul_of_nonneg_left _ (aF0 i)
    have : Ex p O (gR i.2.1) = fc n M p L (insert v i.2.1).card 1 := by
      simp only [gR]
      rw [hO, Ex_rev p (fun S => failB M S (stR i.2.1) L),
        Ex_failB M p L (insert v i.2.1) {v} (by simp)]
      simp [stR]
    rw [this]
    apply hB
    have := Finset.card_insert_le v i.2.1
    omega
  -- term (c)
  have termC : ∀ i ∈ IF, ∀ r ∈ IR i.2.2,
      Ex p O (fun S => fF i S * (fR i.2.1 r S * gN i.2.2 r.2.2 S)) ≤
        Ex p O (fF i) * Ex p O (fR i.2.1 r) * (1 - p) ^ (M * M) := by
    intro i hi r hr
    simp only [IF, Finset.mem_filter] at hi
    obtain ⟨_, hdisFP, hv, _, hFc⟩ := hi
    simp only [IR, Finset.mem_filter] at hr
    obtain ⟨_, hdF'Q, hdFQ, hdFF', hF'c⟩ := hr
    set P := i.2.1
    set F := i.2.2
    set Q := r.2.1
    set F' := r.2.2
    have hZ3 : F ×ˢ F' ⊆ O := by
      intro e he
      rw [Finset.mem_product] at he
      rw [hO, Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => ?_⟩
      exact Finset.disjoint_left.1 hdFF' he.1 (h ▸ he.2)
    have hZ12 : Z1 P ∪ Z2 P Q ⊆ O := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hd12 : Disjoint (Z1 P) (Z2 P Q) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.1 h2).2.2.2 (Finset.mem_filter.1 h1).2
    have hd3 : Disjoint (Z1 P ∪ Z2 P Q) (F ×ˢ F') := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_product] at h2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact Finset.disjoint_left.1 hdisFP h2.1 (Finset.mem_filter.1 h1).2
      · exact Finset.disjoint_left.1 hdF'Q h2.2 (Finset.mem_filter.1 h1).2.1
    have l1 := local_mono O (Z1 P) (Z1 P ∪ Z2 P Q) Finset.subset_union_left (fF i) (locF i)
    have l2 := local_mono O (Z2 P Q) (Z1 P ∪ Z2 P Q) Finset.subset_union_right (fR P r)
      (locR2 P hv r)
    have e1 : Ex p O (fun S => fF i S * (fR P r S * gN F F' S)) =
        Ex p O (fun S => (fF i S * fR P r S) * gN F F' S) :=
      Ex_congr p O _ _ fun S _ => by ring
    rw [e1, Ex_mul_local p O (Z1 P ∪ Z2 P Q) (F ×ˢ F') hZ12 hZ3 hd3
      (fun S => fF i S * fR P r S) (gN F F')
      (fun S hS => local_mul O _ (fF i) (fR P r) l1 l2 S hS) (locN F F'),
      Ex_mul_local p O (Z1 P) (Z2 P Q) (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd12
        (fF i) (fR P r) (locF i) (locR2 P hv r)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (aF0 i) (aR0 P r))
    simp only [gN]
    rw [Ex_noarc p O (F ×ˢ F') hZ3, Finset.card_product]
    exact pow_le_pow_of_le_one hp1' (by linarith) (Nat.mul_le_mul hFc hF'c)
  -- assemble
  have hq0 : 0 ≤ (1 - p) ^ (M * M) := pow_nonneg hp1' _
  calc Ex p O (fun S => if BadPair S u v (2 * L + 1) then 1 else 0)
      ≤ Ex p O RHS := Ex_mono p hp0 hp1 O _ _ hpt
    _ = Ex p O (fun S => failB M S stF L) + (∑ i ∈ IF, Ex p O (fun S => fF i S * gR i.2.1 S) +
          ∑ i ∈ IF, ∑ r ∈ IR i.2.2, Ex p O (fun S => fF i S * (fR i.2.1 r S * gN i.2.2 r.2.2 S))) := by
        simp only [RHS]
        rw [Ex_add, Ex_add, Ex_sum, Ex_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Ex_sum]
    _ ≤ B + (B + (1 - p) ^ (M * M)) := by
        rw [hEF]
        gcongr
        · exact hB 1 (by omega)
        · calc ∑ i ∈ IF, Ex p O (fun S => fF i S * gR i.2.1 S)
              ≤ ∑ i ∈ IF, Ex p O (fF i) * B := Finset.sum_le_sum termB
            _ = (∑ i ∈ IF, Ex p O (fF i)) * B := by rw [Finset.sum_mul]
            _ ≤ 1 * B := mul_le_mul_of_nonneg_right aF hB0
            _ = B := one_mul B
        · calc ∑ i ∈ IF, ∑ r ∈ IR i.2.2, Ex p O (fun S => fF i S * (fR i.2.1 r S * gN i.2.2 r.2.2 S))
              ≤ ∑ i ∈ IF, ∑ r ∈ IR i.2.2, Ex p O (fF i) * Ex p O (fR i.2.1 r) * (1 - p) ^ (M * M) :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun r hr => termC i hi r hr
            _ = ∑ i ∈ IF, Ex p O (fF i) * (1 - p) ^ (M * M) * ∑ r ∈ IR i.2.2, Ex p O (fR i.2.1 r) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            _ ≤ ∑ i ∈ IF, Ex p O (fF i) * (1 - p) ^ (M * M) * 1 :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (aR _ _)
                  (mul_nonneg (aF0 i) hq0)
            _ = (∑ i ∈ IF, Ex p O (fF i)) * (1 - p) ^ (M * M) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ ≤ 1 * (1 - p) ^ (M * M) := mul_le_mul_of_nonneg_right aF hq0
            _ = (1 - p) ^ (M * M) := one_mul _
    _ = 2 * B + (1 - p) ^ (M * M) := by ring

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP


noncomputable def e1 (ε : ℝ) : ℝ := min ε 1
noncomputable def cc (ε : ℝ) : ℝ := e1 ε ^ 2 / 128
noncomputable def om (ε : ℝ) (n : ℕ) : ℝ := 40 / cc ε * Real.log n
noncomputable def Tn (ε : ℝ) (n : ℕ) : ℕ := ⌈Real.log n / Real.log (1 + e1 ε / 4)⌉₊
noncomputable def Bc (ε : ℝ) : ℝ := ((e1 ε / 16) * (40 / cc ε) + 40) / cc ε
noncomputable def Ln (ε : ℝ) (n : ℕ) : ℕ := Tn ε n + ⌈Bc ε * Real.log n⌉₊
noncomputable def Mn (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.log n ^ 3⌋₊
noncomputable def bC (ε : ℝ) : ℝ := 2 * (Bc ε + 1 / Real.log (1 + e1 ε / 4)) + 5

namespace PRM





theorem e1_pos {ε : ℝ} (hε : 0 < ε) : 0 < e1 ε := lt_min hε one_pos
theorem e1_le_one (ε : ℝ) : e1 ε ≤ 1 := min_le_right _ _
theorem e1_le (ε : ℝ) : e1 ε ≤ ε := min_le_left _ _
theorem cc_pos {ε : ℝ} (hε : 0 < ε) : 0 < cc ε := by
  unfold cc; have := e1_pos hε; positivity
theorem lg_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.log (1 + e1 ε / 4) :=
  Real.log_pos (by linarith [e1_pos hε])
theorem Bc_pos {ε : ℝ} (hε : 0 < ε) : 0 < Bc ε := by
  unfold Bc; have := e1_pos hε; have := cc_pos hε; positivity
theorem cc_Bc {ε : ℝ} (hε : 0 < ε) : cc ε * Bc ε = (e1 ε / 16) * (40 / cc ε) + 40 := by
  unfold Bc; field_simp [(cc_pos hε).ne']

noncomputable def AA (ε : ℝ) : ℝ := 1 / Real.log (1 + e1 ε / 4) + Bc ε
theorem AA_pos {ε : ℝ} (hε : 0 < ε) : 0 < AA ε := by
  unfold AA; have := lg_pos hε; have := Bc_pos hε; positivity

theorem Tn_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    (Tn ε n : ℝ) ≤ Real.log n / Real.log (1 + e1 ε / 4) + 1 := by
  unfold Tn
  have : 0 ≤ Real.log n / Real.log (1 + e1 ε / 4) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (lg_pos hε).le
  exact (Nat.ceil_lt_add_one this).le

theorem Tn_ge (ε : ℝ) (n : ℕ) :
    Real.log n / Real.log (1 + e1 ε / 4) ≤ (Tn ε n : ℝ) := Nat.le_ceil _

theorem Ln_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    (Ln ε n : ℝ) ≤ AA ε * Real.log n + 2 := by
  unfold Ln AA
  push_cast
  have h1 := Tn_le hε n hn
  have h0 : 0 ≤ Bc ε * Real.log n :=
    mul_nonneg (Bc_pos hε).le (Real.log_nonneg (by exact_mod_cast hn))
  have h2 := (Nat.ceil_lt_add_one h0).le
  have : Real.log n / Real.log (1 + e1 ε / 4) = 1 / Real.log (1 + e1 ε / 4) * Real.log n := by ring
  rw [this] at h1
  linarith

theorem Ln_sub_Tn (ε : ℝ) (n : ℕ) :
    Bc ε * Real.log n ≤ (Ln ε n : ℝ) - Tn ε n := by
  unfold Ln; push_cast
  have := Nat.le_ceil (Bc ε * Real.log n)
  linarith

theorem pow_Tn_ge {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ≤ (1 + e1 ε / 4) ^ Tn ε n := by
  have hl := lg_pos hε
  have hpos : 0 < 1 + e1 ε / 4 := by linarith [e1_pos hε]
  have h1 : Real.log n ≤ Tn ε n * Real.log (1 + e1 ε / 4) := by
    have := Tn_ge ε n
    rwa [div_le_iff₀ hl] at this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_log hnpos, ← Real.exp_log (pow_pos hpos _), Real.log_pow]
  exact Real.exp_le_exp.2 h1

theorem exp_neg40 (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-(40 * Real.log n)) = ((n : ℝ) ^ 40)⁻¹ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_neg, show (40 : ℝ) * Real.log n = ((40 : ℕ) : ℝ) * Real.log n by norm_num,
    Real.exp_nat_mul, Real.exp_log hnpos]

theorem exp_neg30 (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-(30 * Real.log n)) = ((n : ℝ) ^ 30)⁻¹ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_neg, show (30 : ℝ) * Real.log n = ((30 : ℕ) : ℝ) * Real.log n by norm_num,
    Real.exp_nat_mul, Real.exp_log hnpos]

theorem qz_ge (p : ℝ) (z : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * z * (1 - p * z) ≤ qz p z := by
  unfold qz
  have h1 : (1 - p) ^ z * (1 + p) ^ z ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 + (z : ℝ) * p ≤ (1 + p) ^ z := one_add_mul_le_pow (by linarith) z
  have h3 : 0 ≤ (1 - p) ^ z := pow_nonneg (by linarith) _
  have h4 : (1 - p) ^ z * (1 + z * p) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 h3) h1
  have hz : 0 ≤ (z : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
  set x := (z : ℝ) * p
  set a := (1 - p) ^ z
  have k1 : x ≤ (1 - a) * (1 + x) := by linarith [h4, show (1 - a) * (1 + x) = 1 + x - a * (1 + x) by ring]
  have k2 : x * (1 - x) * (1 + x) ≤ x := by
    have : 0 ≤ x * x * x := by positivity
    linarith [show x * (1 - x) * (1 + x) = x - x * x * x by ring]
  have k3 : 0 < 1 + x := by linarith
  have k4 : x * (1 - x) ≤ 1 - a := le_of_mul_le_mul_right (k2.trans k1) k3
  calc p * z * (1 - p * z) = x * (1 - x) := by ring
    _ ≤ 1 - a := k4





noncomputable def Lam (ε K : ℝ) : ℝ := 1 + 64 * (AA ε + 2) / e1 ε + 16 * K / e1 ε

theorem lam_facts {ε K lam : ℝ} (hε : 0 < ε) (hK : 0 < K) (h : Lam ε K ≤ lam) :
    1 ≤ lam ∧ AA ε + 2 ≤ e1 ε * lam / 64 ∧ 2 * K ≤ e1 ε * lam / 8 := by
  have he := e1_pos hε
  have hA := AA_pos hε
  unfold Lam at h
  have h1 : 0 ≤ 64 * (AA ε + 2) / e1 ε := by positivity
  have h2 : 0 ≤ 16 * K / e1 ε := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · have : 64 * (AA ε + 2) / e1 ε ≤ lam := by linarith
    rw [div_le_iff₀ he] at this; linarith
  · have : 16 * K / e1 ε ≤ lam := by linarith
    rw [div_le_iff₀ he] at this; linarith

theorem M_facts (n : ℕ) (lam : ℝ) (hl : lam = Real.log n) (hl1 : 1 ≤ lam)
    (hpoly : 120 * lam ^ 7 ≤ n) :
    (Mn n : ℝ) * lam ^ 3 ≤ n ∧ (n : ℝ) ≤ 2 * Mn n * lam ^ 3 ∧ 2 ≤ Mn n := by
  have hl3 : 0 < lam ^ 3 := by positivity
  have hx : (n : ℝ) / lam ^ 3 ≥ 120 := by
    rw [ge_iff_le, le_div_iff₀ hl3]
    have : lam ^ 3 ≤ lam ^ 7 := pow_le_pow_right₀ hl1 (by norm_num)
    linarith
  have hfl : (Mn n : ℝ) ≤ n / lam ^ 3 := by
    unfold Mn; rw [← hl]; exact Nat.floor_le (by linarith)
  have hfg : (n : ℝ) / lam ^ 3 - 1 < Mn n := by
    unfold Mn; rw [← hl]; exact Nat.sub_one_lt_floor _
  refine ⟨?_, ?_, ?_⟩
  · rwa [le_div_iff₀ hl3] at hfl
  · have : (n : ℝ) / lam ^ 3 ≤ 2 * Mn n := by linarith
    rw [div_le_iff₀ hl3] at this
    linarith [show (2 : ℝ) * Mn n * lam ^ 3 = 2 * Mn n * lam ^ 3 from rfl]
  · have : (1 : ℝ) < Mn n := by linarith
    have h' : 1 < Mn n := by exact_mod_cast this
    omega

theorem LM_bound (L M lam x A e : ℝ) (hM0 : 0 ≤ M) (hl1 : 1 ≤ lam) (he : 0 < e)
    (hL : L ≤ A * lam + 2) (hA : 0 < A) (hlA : A + 2 ≤ e * lam / 64) (hMx : M * lam ^ 3 ≤ x)
    (hx : 64 / e ≤ x) : 2 * L * M + 2 ≤ e * x / 8 := by
  have hlM : 0 ≤ lam * M := by positivity
  have h1 : L * M ≤ (A + 2) * (lam * M) := by
    have : L ≤ (A + 2) * lam := by nlinarith
    nlinarith
  have h2 : lam * (lam * M) ≤ x := by
    have : lam * (lam * M) ≤ lam ^ 3 * M := by
      have : lam ^ 2 ≤ lam ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
      nlinarith
    nlinarith
  have h3 : (A + 2) * (lam * M) ≤ e / 64 * (lam * (lam * M)) := by
    have := mul_le_mul_of_nonneg_right hlA hlM
    nlinarith
  have h4 : 2 ≤ e * x / 16 := by
    rw [div_le_iff₀ he] at hx; linarith
  have h5 : e / 64 * (lam * (lam * M)) ≤ e / 64 * x := mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

theorem p_facts (ε K : ℝ) (n j : ℕ) (hn : 3 ≤ n) (hε : 0 < ε)
    (hj1 : (1 + ε) * n ≤ j) (hj2 : (j : ℝ) ≤ K * n * Real.log n) (hjN : j ≤ numPairs n) :
    0 ≤ (j : ℝ) / numPairs n ∧ (j : ℝ) / numPairs n ≤ 1 ∧ 1 + ε ≤ n * ((j : ℝ) / numPairs n) ∧
      (j : ℝ) / numPairs n * n ≤ 2 * K * Real.log n := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (numPairs n : ℝ) = n * ((n : ℝ) - 1) := by
    unfold numPairs; push_cast [Nat.cast_sub hn1]; ring
  have hNpos : (0 : ℝ) < numPairs n := by rw [hNR]; nlinarith
  generalize hp : (j : ℝ) / numPairs n = p
  have hpN : p * (n * ((n : ℝ) - 1)) = j := by
    rw [← hp, ← hNR, div_mul_cancel₀ _ hNpos.ne']
  have hp0 : 0 ≤ p := by rw [← hp]; exact div_nonneg (Nat.cast_nonneg _) hNpos.le
  refine ⟨hp0, ?_, ?_, ?_⟩
  · rw [← hp, div_le_one hNpos]; exact_mod_cast hjN
  · have : (1 + ε) * n ≤ p * (n - 1) * n := by nlinarith
    have h' : 1 + ε ≤ p * (n - 1) := le_of_mul_le_mul_right this (by linarith)
    nlinarith
  · have : p * ((n : ℝ) - 1) * n ≤ K * Real.log n * n := by nlinarith
    have h' : p * ((n : ℝ) - 1) ≤ K * Real.log n := le_of_mul_le_mul_right this (by linarith)
    nlinarith

theorem pM_bound (p M lam K e : ℝ) (hp0 : 0 ≤ p) (hM0 : 0 ≤ M) (hl1 : 1 ≤ lam) (x : ℝ)
    (hMx : M * lam ^ 3 ≤ x) (hpx : p * x ≤ 2 * K * lam) (hK : 2 * K ≤ e * lam / 8) :
    p * M ≤ e / 8 := by
  have hpM0 : 0 ≤ p * M := by positivity
  have h1 : p * M * lam ^ 3 ≤ 2 * K * lam := by
    have := mul_le_mul_of_nonneg_left hMx hp0
    nlinarith
  have h1' : p * M * lam ^ 2 * lam ≤ 2 * K * lam := by
    have : p * M * lam ^ 2 * lam = p * M * lam ^ 3 := by ring
    linarith
  have h1'' : p * M * lam ^ 2 ≤ 2 * K := le_of_mul_le_mul_right h1' (by linarith)
  have h2 : p * M * lam ≤ p * M * lam ^ 2 := by
    have : lam ≤ lam ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hpM0
  have h3 : p * M * lam ≤ e / 8 * lam := by nlinarith
  exact le_of_mul_le_mul_right h3 (by linarith)

theorem growth_arith (e x p z u δ q : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hδ : δ = e / 8)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hp : 0 ≤ p) (hnp : 1 + e ≤ x * p) (hu : u ≤ e * x / 8)
    (hP : p * z ≤ δ) (hq : p * z * (1 - p * z) ≤ q) :
    (1 + e / 2) * z ≤ (x - u) * q := by
  have hδ1 : 0 ≤ 1 - δ := by rw [hδ]; linarith
  have ha : x * (1 - δ) ≤ x - u := by rw [hδ]; nlinarith
  have hPz : 0 ≤ p * z := by positivity
  have hb : p * z * (1 - δ) ≤ q := le_trans (mul_le_mul_of_nonneg_left (by linarith) hPz) hq
  have hc : x * (1 - δ) * (p * z * (1 - δ)) ≤ (x - u) * q :=
    mul_le_mul ha hb (by positivity) (by nlinarith)
  have h1 : (1 + e / 2) ≤ (1 + e) * (1 - δ) ^ 2 := by
    rw [hδ]; nlinarith [mul_pos he he, mul_pos (mul_pos he he) he]
  have h2 : (1 + e) * (1 - δ) ^ 2 ≤ (x * p) * (1 - δ) ^ 2 :=
    mul_le_mul_of_nonneg_right hnp (by positivity)
  calc (1 + e / 2) * z ≤ (x * p) * (1 - δ) ^ 2 * z :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hz
    _ = x * (1 - δ) * (p * z * (1 - δ)) := by ring
    _ ≤ _ := hc

theorem sq_arith (M p lam x : ℝ) (hl1 : 1 ≤ lam) (hx : 0 < x) (hM0 : 0 ≤ M) (hp : 0 ≤ p)
    (hxM : x ≤ 2 * M * lam ^ 3) (hpoly : 120 * lam ^ 7 ≤ x) (hxp : 1 ≤ x * p) :
    30 * lam ≤ M * M * p := by
  have hl6 : 0 < lam ^ 6 := by positivity
  have k1 : x * x ≤ 4 * (M * M) * lam ^ 6 := by
    have : x * x ≤ (2 * M * lam ^ 3) * (2 * M * lam ^ 3) := mul_le_mul hxM hxM hx.le (by linarith)
    nlinarith
  have k2 : 120 * lam ^ 7 * x ≤ x * x := mul_le_mul_of_nonneg_right hpoly hx.le
  have k3 : (30 * lam * x) * lam ^ 6 ≤ (M * M) * lam ^ 6 := by
    have : 120 * lam ^ 7 * x = 4 * ((30 * lam * x) * lam ^ 6) := by ring
    nlinarith
  have k4 : 30 * lam * x ≤ M * M := le_of_mul_le_mul_right k3 hl6
  have k5 : 30 * lam * x ≤ M * M * p * x := by
    have : M * M ≤ M * M * (x * p) := le_mul_of_one_le_right (by positivity) hxp
    nlinarith
  exact le_of_mul_le_mul_right k5 hx





theorem om_ge_one {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hl1 : 1 ≤ Real.log n) : 1 ≤ om ε n := by
  unfold om
  have hcc := cc_pos hε
  have : 1 ≤ 40 / cc ε := by
    rw [one_le_div hcc]; unfold cc
    have := e1_le_one ε; have := e1_pos hε; nlinarith
  nlinarith

theorem exps_bound {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn1 : 1 ≤ n) (hL10 : (Ln ε n : ℝ) + 1 ≤ (n : ℝ) ^ 10) :
    (Ln ε n : ℝ) * Real.exp (-(e1 ε ^ 2 / 128) * om ε n) +
        Real.exp ((e1 ε / 16) * (om ε n - 1) - (e1 ε ^ 2 / 128) * ((Ln ε n : ℝ) - Tn ε n)) ≤
      ((n : ℝ) ^ 30)⁻¹ := by
  have hcc := cc_pos hε
  have hccdef : e1 ε ^ 2 / 128 = cc ε := rfl
  rw [hccdef]
  have hcw : cc ε * om ε n = 40 * Real.log n := by
    unfold om; field_simp
  have hex1 : Real.exp (-cc ε * om ε n) = ((n : ℝ) ^ 40)⁻¹ := by
    rw [neg_mul, hcw]; exact exp_neg40 n hn1
  have hLT := Ln_sub_Tn ε n
  have hcB := cc_Bc hε
  have hexp2 : e1 ε / 16 * (om ε n - 1) - cc ε * ((Ln ε n : ℝ) - Tn ε n) ≤ -(40 * Real.log n) := by
    have h1 : cc ε * (Bc ε * Real.log n) ≤ cc ε * ((Ln ε n : ℝ) - Tn ε n) :=
      mul_le_mul_of_nonneg_left hLT hcc.le
    have h2 : e1 ε / 16 * om ε n = e1 ε / 16 * (40 / cc ε) * Real.log n := by unfold om; ring
    have h3 : cc ε * (Bc ε * Real.log n) = (e1 ε / 16 * (40 / cc ε) + 40) * Real.log n := by
      rw [← mul_assoc, hcB]
    have h4 : 0 ≤ e1 ε / 16 := by have := e1_pos hε; positivity
    nlinarith
  have hex2 : Real.exp (e1 ε / 16 * (om ε n - 1) - cc ε * ((Ln ε n : ℝ) - Tn ε n)) ≤
      ((n : ℝ) ^ 40)⁻¹ := by
    rw [← exp_neg40 n hn1]; exact Real.exp_le_exp.2 hexp2
  rw [hex1]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < ((n : ℝ) ^ 40)⁻¹ := by positivity
  calc (Ln ε n : ℝ) * ((n : ℝ) ^ 40)⁻¹ +
        Real.exp (e1 ε / 16 * (om ε n - 1) - cc ε * ((Ln ε n : ℝ) - Tn ε n))
      ≤ (Ln ε n : ℝ) * ((n : ℝ) ^ 40)⁻¹ + ((n : ℝ) ^ 40)⁻¹ := by linarith
    _ = ((Ln ε n : ℝ) + 1) * ((n : ℝ) ^ 40)⁻¹ := by ring
    _ ≤ (n : ℝ) ^ 10 * ((n : ℝ) ^ 40)⁻¹ := mul_le_mul_of_nonneg_right hL10 hpos.le
    _ = ((n : ℝ) ^ 30)⁻¹ := by
      have : (n : ℝ) ≠ 0 := hnpos.ne'
      field_simp

theorem Ln_pow {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn1 : 1 ≤ n) (hbig : AA ε + 3 ≤ (n : ℝ)) :
    (Ln ε n : ℝ) + 1 ≤ (n : ℝ) ^ 10 := by
  have hL := Ln_le hε n hn1
  have hA := AA_pos hε
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith); linarith
  have h1 : (Ln ε n : ℝ) + 1 ≤ (AA ε + 3) * n := by nlinarith
  have h2 : (AA ε + 3) * n ≤ (n : ℝ) * n := by nlinarith
  have h3 : (n : ℝ) * n ≤ (n : ℝ) ^ 10 := by
    rw [← pow_two]; exact pow_le_pow_right₀ hnR (by norm_num)
  linarith

theorem pow_M_bound (n : ℕ) (hn1 : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : 30 * Real.log n ≤ (Mn n : ℝ) * Mn n * p) :
    (1 - p) ^ (Mn n * Mn n) ≤ ((n : ℝ) ^ 30)⁻¹ := by
  have h1 : (1 - p) ^ (Mn n * Mn n) ≤ Real.exp (-p) ^ (Mn n * Mn n) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
  rw [← Real.exp_nat_mul] at h1
  refine h1.trans ?_
  rw [← exp_neg30 n hn1]
  apply Real.exp_le_exp.2
  push_cast
  linarith

theorem bC_bound {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn1 : 1 ≤ n) (hl1 : 1 ≤ Real.log n) :
    ((2 * Ln ε n + 1 : ℕ) : ℝ) ≤ bC ε * Real.log n := by
  have hL := Ln_le hε n hn1
  have hA := AA_pos hε
  push_cast
  have : bC ε = 2 * AA ε + 5 := by unfold bC AA; ring
  rw [this]
  nlinarith

theorem params_det (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) (n : ℕ) (hn : 3 ≤ n)
    (hΛ : Lam ε K ≤ Real.log n) (hbig : 64 / e1 ε + AA ε + 3 ≤ (n : ℝ))
    (hpoly : 120 * Real.log n ^ 7 ≤ n) (j : ℕ)
    (hj1 : (1 + ε) * n ≤ j) (hj2 : (j : ℝ) ≤ K * n * Real.log n) (hjN : j ≤ numPairs n) :
      2 ≤ Mn n ∧
      (∀ u z : ℕ, u ≤ 2 * Ln ε n * Mn n + 2 → 1 ≤ z → z < Mn n →
        (1 + e1 ε / 2) * z ≤ ((n - u : ℕ) : ℝ) * qz ((j : ℝ) / numPairs n) z) ∧
      1 ≤ om ε n ∧
      (Mn n : ℝ) ≤ (1 + e1 ε / 4) ^ Tn ε n * om ε n ∧
      (Ln ε n : ℝ) * Real.exp (-(e1 ε ^ 2 / 128) * om ε n) +
          Real.exp ((e1 ε / 16) * (om ε n - 1) - (e1 ε ^ 2 / 128) * ((Ln ε n : ℝ) - Tn ε n)) ≤
        ((n : ℝ) ^ 30)⁻¹ ∧
      (1 - (j : ℝ) / numPairs n) ^ (Mn n * Mn n) ≤ ((n : ℝ) ^ 30)⁻¹ ∧
      ((2 * Ln ε n + 1 : ℕ) : ℝ) ≤ bC ε * Real.log n := by
  obtain ⟨hl1, hlA, hlK⟩ := lam_facts hε hK hΛ
  obtain ⟨hM1, hM2, hM3⟩ := M_facts n (Real.log n) rfl hl1 hpoly
  have he := e1_pos hε
  have hA := AA_pos hε
  have hn1 : 1 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h64 : 0 ≤ 64 / e1 ε := by positivity
  have hL := Ln_le hε n hn1
  have hM0 : (0 : ℝ) ≤ Mn n := Nat.cast_nonneg _
  have hLM := LM_bound (Ln ε n) (Mn n) (Real.log n) n (AA ε) (e1 ε) hM0 hl1 he hL hA hlA hM1
    (by linarith)
  obtain ⟨hp0, hp1, hnp, hpn⟩ := p_facts ε K n j hn hε hj1 hj2 hjN
  have hpM := pM_bound _ _ _ K (e1 ε) hp0 hM0 hl1 _ hM1 hpn hlK
  refine ⟨hM3, ?_, om_ge_one hε n hl1, ?_, exps_bound hε n hn1 (Ln_pow hε n hn1 (by linarith)),
    ?_, bC_bound hε n hn1 hl1⟩
  · intro u z hu hz1 hzM
    have huR : (u : ℝ) ≤ 2 * Ln ε n * Mn n + 2 := by exact_mod_cast hu
    have hun : u ≤ n := by
      have : (u : ℝ) ≤ n := by nlinarith [e1_le_one ε]
      exact_mod_cast this
    rw [Nat.cast_sub hun]
    have hzR : (z : ℝ) ≤ Mn n := by
      have : z ≤ Mn n := hzM.le
      exact_mod_cast this
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
    have hP : (j : ℝ) / numPairs n * z ≤ e1 ε / 8 :=
      le_trans (mul_le_mul_of_nonneg_left hzR hp0) hpM
    exact growth_arith (e1 ε) n _ z u (e1 ε / 8) _ he (e1_le_one ε) rfl (by linarith) hz0 hp0
      (by linarith [e1_le ε]) (by linarith) hP (qz_ge _ z hp0 hp1)
  · have h1 := pow_Tn_ge hε n hn1
    have hom := om_ge_one hε n hl1
    have : 0 ≤ (1 + e1 ε / 4) ^ Tn ε n := by have := e1_pos hε; positivity
    have hMn : (Mn n : ℝ) ≤ n := by
      have : (Mn n : ℝ) ≤ Mn n * Real.log n ^ 3 := le_mul_of_one_le_right hM0 (one_le_pow₀ hl1)
      linarith
    nlinarith
  · apply pow_M_bound n hn1 _ hp0 hp1
    exact sq_arith _ _ _ n hl1 (by linarith) hM0 hp0 hM2 hpoly (by linarith)





open Filter

theorem ev_log_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

theorem ev_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop c

theorem ev_poly : ∀ᶠ n : ℕ in atTop, 120 * Real.log n ^ 7 ≤ (n : ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 7)).bound (c := 1 / 120) (by norm_num)
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2, ev_ge 1] with n hn hn1
  simp only [Function.comp, id, Real.norm_eq_abs] at hn
  have h3 : Real.log n ^ 7 ≤ 1 / 120 * |(n : ℝ)| := le_trans (le_abs_self _) hn
  rw [abs_of_nonneg (by linarith)] at h3
  linarith

theorem params_final (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ j : ℕ,
      (1 + ε) * n ≤ j → (j : ℝ) ≤ K * n * Real.log n → j ≤ numPairs n →
      2 ≤ Mn n ∧
      (∀ u z : ℕ, u ≤ 2 * Ln ε n * Mn n + 2 → 1 ≤ z → z < Mn n →
        (1 + e1 ε / 2) * z ≤ ((n - u : ℕ) : ℝ) * qz ((j : ℝ) / numPairs n) z) ∧
      1 ≤ om ε n ∧
      (Mn n : ℝ) ≤ (1 + e1 ε / 4) ^ Tn ε n * om ε n ∧
      (Ln ε n : ℝ) * Real.exp (-(e1 ε ^ 2 / 128) * om ε n) +
          Real.exp ((e1 ε / 16) * (om ε n - 1) - (e1 ε ^ 2 / 128) * ((Ln ε n : ℝ) - Tn ε n)) ≤
        ((n : ℝ) ^ 30)⁻¹ ∧
      (1 - (j : ℝ) / numPairs n) ^ (Mn n * Mn n) ≤ ((n : ℝ) ^ 30)⁻¹ ∧
      ((2 * Ln ε n + 1 : ℕ) : ℝ) ≤ bC ε * Real.log n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((ev_log_ge (Lam ε K)).and (ev_ge (64 / e1 ε + AA ε + 3))).and ev_poly)
  refine ⟨n₀, fun n hn hn3 j hj1 hj2 hjN => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn₀ n hn
  exact params_det ε K hε hK n hn3 h1 h2 h3 j hj1 hj2 hjN


end PRM

theorem params (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ j : ℕ,
      (1 + ε) * n ≤ j → (j : ℝ) ≤ K * n * Real.log n → j ≤ numPairs n →
      2 ≤ Mn n ∧
      (∀ u z : ℕ, u ≤ 2 * Ln ε n * Mn n + 2 → 1 ≤ z → z < Mn n →
        (1 + e1 ε / 2) * z ≤ ((n - u : ℕ) : ℝ) * qz ((j : ℝ) / numPairs n) z) ∧
      1 ≤ om ε n ∧
      (Mn n : ℝ) ≤ (1 + e1 ε / 4) ^ Tn ε n * om ε n ∧
      (Ln ε n : ℝ) * Real.exp (-(e1 ε ^ 2 / 128) * om ε n) +
          Real.exp ((e1 ε / 16) * (om ε n - 1) - (e1 ε ^ 2 / 128) * ((Ln ε n : ℝ) - Tn ε n)) ≤
        ((n : ℝ) ^ 30)⁻¹ ∧
      (1 - (j : ℝ) / numPairs n) ^ (Mn n * Mn n) ≤ ((n : ℝ) ^ 30)⁻¹ ∧
      ((2 * Ln ε n + 1 : ℕ) : ℝ) ≤ bC ε * Real.log n :=
  PRM.params_final ε K hε hK

end ExactDynamicSSSP.ExpectedUpdate.SUP


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.SUP


theorem br_sample_adj {n : ℕ} (g : Sample n) (x y : Fin n) :
    g.graph.Adj x y ↔ (x, y) ∈ g.1 ∧ x ≠ y := by
  unfold WDigraph.Adj Sample.graph
  simp only
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h

theorem br_walk_singleton {n : ℕ} (G : WDigraph n) (a b c : Fin n) :
    G.IsWalkFrom a b [c] ↔ a = c ∧ b = c := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_singleton,
    Option.some.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by simp, List.isChain_singleton _⟩, h1.symm, h2.symm⟩

theorem br_walk_cons_cons {n : ℕ} (G : WDigraph n) (a b c d : Fin n) (l : List (Fin n)) :
    G.IsWalkFrom a b (c :: d :: l) ↔ a = c ∧ G.Adj c d ∧ G.IsWalkFrom d b (d :: l) := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_cons_cons,
    Option.some.injEq, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3.symm, h1, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3⟩, h1.symm, h4⟩

theorem br_walk_SR {n : ℕ} (g : Sample n) (y : Fin n) :
    ∀ (l : List (Fin n)) (x : Fin n), g.graph.IsWalkFrom x y l → SR g.1 ∅ (WDigraph.hops l) x y
  | [], _, h => absurd rfl h.1.1
  | [c], x, h => by
    obtain ⟨rfl, rfl⟩ := (br_walk_singleton _ _ _ _).1 h
    exact SR_refl _ _ _ (Finset.notMem_empty _) _
  | c :: d :: l, x, h => by
    obtain ⟨rfl, hcd, hw⟩ := (br_walk_cons_cons _ _ _ _ _ _).1 h
    have ih := br_walk_SR g y (d :: l) d hw
    have e : WDigraph.hops (x :: d :: l) = WDigraph.hops (d :: l) + 1 := by
      simp [WDigraph.hops]
    rw [e]
    exact SR_cons _ _ _ x d y (Finset.notMem_empty _) ((br_sample_adj g x d).1 hcd).1 ih

theorem br_SR_walk {n : ℕ} (g : Sample n) (y : Fin n) : ∀ (d : ℕ) (x : Fin n),
    SR g.1 ∅ d x y → ∃ l, g.graph.IsWalkFrom x y l ∧ WDigraph.hops l ≤ d
  | 0, x, h => by
    obtain ⟨rfl, _⟩ := h
    exact ⟨[x], (br_walk_singleton _ _ _ _).2 ⟨rfl, rfl⟩, by simp [WDigraph.hops]⟩
  | d + 1, x, h => by
    rcases h with ⟨rfl, _⟩ | ⟨_, z, hz, h⟩
    · exact ⟨[x], (br_walk_singleton _ _ _ _).2 ⟨rfl, rfl⟩, by simp [WDigraph.hops]⟩
    · obtain ⟨l, hl, hh⟩ := br_SR_walk g y d z h
      by_cases hxz : x = z
      · subst hxz; exact ⟨l, hl, by omega⟩
      · obtain ⟨t, rfl⟩ : ∃ t, l = z :: t := by
          rcases l with _ | ⟨c, t⟩
          · exact absurd rfl hl.1.1
          · have := hl.2.1
            simp only [List.head?_cons, Option.some.injEq] at this
            exact ⟨t, by rw [this]⟩
        refine ⟨x :: z :: t, (br_walk_cons_cons _ _ _ _ _ _).2
          ⟨rfl, (br_sample_adj g x z).2 ⟨hz, hxz⟩, hl⟩, ?_⟩
        simp only [WDigraph.hops, List.length_cons] at hh ⊢
        omega

theorem bridge_reach {n : ℕ} (g : Sample n) (x y : Fin n) (h : g.graph.Reach x y) :
    ∃ d, SR g.1 ∅ d x y := by
  obtain ⟨l, hl⟩ := h
  exact ⟨_, br_walk_SR g y l x hl⟩

theorem bridge_udist {n : ℕ} (g : Sample n) (x y : Fin n) (d : ℕ) (h : SR g.1 ∅ d x y) :
    g.graph.udist x y ≤ d := by
  classical
  obtain ⟨l, hl, hh⟩ := br_SR_walk g y d x h
  unfold WDigraph.udist
  rw [if_pos ⟨l, hl⟩]
  exact (Nat.sInf_le (show WDigraph.hops l ∈ {k | ∃ l, g.graph.IsWalkFrom x y l ∧
    WDigraph.hops l = k} from ⟨l, hl, rfl⟩)).trans hh

end ExactDynamicSSSP.ExpectedUpdate.SUP


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.SUP

theorem lemma_6_8_main (C : ℝ) (hC : 0 < C) (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ j : ℕ,
      (1 + ε) * n ≤ j → (j : ℝ) ≤ K * n * Real.log n → j ≤ numPairs n →
        gnm n C j {g | ∃ x y : Fin n, g.graph.Reach x y ∧
            b * Real.log n < (g.graph.udist x y : ℝ)} ≤
          ENNReal.ofReal (c * (n : ℝ) ^ (-20 : ℝ)) := by
  classical
  obtain ⟨n₀, hpar⟩ := params ε K hε hK
  have he1 : 0 < e1 ε := lt_min hε one_pos
  have he1' : e1 ε ≤ 1 := min_le_right _ _
  refine ⟨bC ε, 3, ?_, by norm_num, max n₀ 3, fun n hn hn3 j hj1 hj2 hjN => ?_⟩
  · -- positivity of b
    have hl : 0 < Real.log (1 + e1 ε / 4) := Real.log_pos (by linarith)
    have hc : 0 < cc ε := by unfold cc; positivity
    have hB : 0 < Bc ε := by unfold Bc; positivity
    unfold bC; positivity
  obtain ⟨hM2, hmean, hω, hT, hBn, hpM, hb⟩ :=
    hpar n (le_trans (le_max_left _ _) hn) hn3 j hj1 hj2 hjN
  set M := Mn n
  set L := Ln ε n
  set p : ℝ := (j : ℝ) / numPairs n with hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hNpos : 0 < numPairs n := by unfold numPairs; exact Nat.mul_pos (by omega) (by omega)
  have hNr : (0 : ℝ) < numPairs n := by exact_mod_cast hNpos
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hNr]; exact_mod_cast hjN
  -- chain bound
  have hchain := chain_bound n M (2 * L * M + 2) (Tn ε n) p (e1 ε) (om ε n) he1 he1' hp0 hp1
    (fun u z hu hz1 hz2 => hmean u z hu hz1 hz2) hω hT
  set B : ℝ := (L : ℝ) * Real.exp (-(e1 ε ^ 2 / 128) * om ε n) +
    Real.exp ((e1 ε / 16) * (om ε n - 1) - (e1 ε ^ 2 / 128) * ((L : ℝ) - Tn ε n))
  have hB : ∀ u0 : ℕ, u0 ≤ L * M + 2 → fc n M p L u0 1 ≤ B := by
    intro u0 hu0
    exact hchain L u0 (by nlinarith)
  -- per pair
  have hpair : ∀ e ∈ offDiagPairs n,
      Ex p (offDiagPairs n) (fun S => if BadPair S e.1 e.2 (2 * L + 1) then 1 else 0) ≤
        3 * ((n : ℝ) ^ 30)⁻¹ := by
    intro e he
    have hne : e.1 ≠ e.2 := by
      unfold offDiagPairs at he; exact (Finset.mem_offDiag.1 he).2.2
    have := pair_bound n M L p hp0 hp1 hM2 B hB e.1 e.2 hne
    linarith
  -- event inclusion
  have hsub : {g : Sample n | ∃ x y : Fin n, g.graph.Reach x y ∧
      bC ε * Real.log n < (g.graph.udist x y : ℝ)} ⊆
      {S : Finset (Fin n × Fin n) | ∃ x y : Fin n, x ≠ y ∧ BadPair S x y (2 * L + 1)} ×ˢ
        Set.univ := by
    rintro g ⟨x, y, hR, hd⟩
    refine ⟨?_, Set.mem_univ _⟩
    have hnot : ¬ SR g.1 ∅ (2 * L + 1) x y := by
      intro h
      have h1 := bridge_udist g x y _ h
      have h2 : (g.graph.udist x y : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    refine ⟨x, y, ?_, bridge_reach g x y hR, hnot⟩
    rintro rfl
    exact hnot (SR_refl _ _ x (Finset.notMem_empty x) _)
  have hEx : Ex p (offDiagPairs n)
      (fun S => if (∃ x y : Fin n, x ≠ y ∧ BadPair S x y (2 * L + 1)) then 1 else 0) ≤
      numPairs n * (3 * ((n : ℝ) ^ 30)⁻¹) := by
    calc Ex p (offDiagPairs n)
          (fun S => if (∃ x y : Fin n, x ≠ y ∧ BadPair S x y (2 * L + 1)) then 1 else 0)
        ≤ Ex p (offDiagPairs n) (fun S => ∑ e ∈ offDiagPairs n,
            (if BadPair S e.1 e.2 (2 * L + 1) then (1 : ℝ) else 0)) := by
          apply Ex_mono p hp0 hp1
          intro S _
          split_ifs with h
          · obtain ⟨x, y, hxy, hb⟩ := h
            have hmem : (x, y) ∈ offDiagPairs n := by
              unfold offDiagPairs; exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _,
                Finset.mem_univ _, hxy⟩
            refine le_trans ?_ (Finset.single_le_sum (f := fun e : Fin n × Fin n =>
              (if BadPair S e.1 e.2 (2 * L + 1) then (1 : ℝ) else 0))
              (fun e _ => by split_ifs <;> norm_num) hmem)
            simp only [hb, if_true, le_refl]
          · exact Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
      _ = ∑ e ∈ offDiagPairs n, Ex p (offDiagPairs n)
            (fun S => if BadPair S e.1 e.2 (2 * L + 1) then 1 else 0) :=
          Ex_sum p _ _ (fun (e : Fin n × Fin n) (S : Finset (Fin n × Fin n)) =>
            if BadPair S e.1 e.2 (2 * L + 1) then (1 : ℝ) else 0)
      _ ≤ ∑ _e ∈ offDiagPairs n, 3 * ((n : ℝ) ^ 30)⁻¹ := Finset.sum_le_sum hpair
      _ = numPairs n * (3 * ((n : ℝ) ^ 30)⁻¹) := by
          rw [Finset.sum_const, rg_card_offDiagPairs, nsmul_eq_mul]
  have hNle : (numPairs n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : numPairs n ≤ n ^ 2 := by unfold numPairs; rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have hfin : ((numPairs n : ℝ) + 1) * (numPairs n * (3 * ((n : ℝ) ^ 30)⁻¹)) ≤
      3 * (n : ℝ) ^ (-20 : ℝ) := by
    have hN1 : (numPairs n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
      have : numPairs n + 1 ≤ n ^ 2 := by
        unfold numPairs
        have : n * (n - 1) + 1 ≤ n * n := by
          rcases n with _ | n
          · omega
          · simp
        rw [sq]; exact this
      exact_mod_cast this
    have hpos : (0 : ℝ) < (n : ℝ) ^ 30 := by positivity
    rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    have h20 : (0 : ℝ) < (n : ℝ) ^ 20 := by positivity
    have key : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ 20 ≤ (n : ℝ) ^ 30 := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hn1 (by norm_num)
    have hN0 : (0 : ℝ) ≤ numPairs n := hNr.le
    calc ((numPairs n : ℝ) + 1) * (numPairs n * (3 * ((n : ℝ) ^ 30)⁻¹))
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (3 * ((n : ℝ) ^ 30)⁻¹)) := by
          gcongr
      _ = 3 * ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) / (n : ℝ) ^ 30 := by field_simp
      _ ≤ 3 * ((n : ℝ) ^ 20)⁻¹ := by
          rw [div_le_iff₀ hpos, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [inv_mul_eq_div, le_div_iff₀ h20]
          linarith
  calc gnm n C j {g | ∃ x y : Fin n, g.graph.Reach x y ∧
          bC ε * Real.log n < (g.graph.udist x y : ℝ)}
      ≤ gnm n C j ({S : Finset (Fin n × Fin n) | ∃ x y : Fin n, x ≠ y ∧
          BadPair S x y (2 * L + 1)} ×ˢ Set.univ) := measure_mono hsub
    _ ≤ uniformOn (arcSetsOfSize n j)
          {S : Finset (Fin n × Fin n) | ∃ x y : Fin n, x ≠ y ∧ BadPair S x y (2 * L + 1)} :=
        gnm_le_uniform n C hC j _
    _ ≤ ENNReal.ofReal (((numPairs n : ℝ) + 1) * Ex p (offDiagPairs n)
          (fun S => if (∃ x y : Fin n, x ≠ y ∧ BadPair S x y (2 * L + 1)) then 1 else 0)) :=
        uniform_le_D n j hjN hNpos (fun S => ∃ x y : Fin n, x ≠ y ∧ BadPair S x y (2 * L + 1))
    _ ≤ ENNReal.ofReal (3 * (n : ℝ) ^ (-20 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        refine le_trans ?_ hfin
        exact mul_le_mul_of_nonneg_left hEx (by positivity)

end ExactDynamicSSSP.ExpectedUpdate.SUP


open ExactDynamicSSSP.ExpectedUpdate in
theorem solution (C : ℝ) (hC : 0 < C) (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ j : ℕ,
      (1 + ε) * n ≤ j → (j : ℝ) ≤ K * n * Real.log n → j ≤ numPairs n →
        gnm n C j {g | ∃ x y : Fin n, g.graph.Reach x y ∧
            b * Real.log n < (g.graph.udist x y : ℝ)} ≤
          ENNReal.ofReal (c * (n : ℝ) ^ (-20 : ℝ)) :=
  ExactDynamicSSSP.ExpectedUpdate.SUP.lemma_6_8_main C hC ε K hε hK
