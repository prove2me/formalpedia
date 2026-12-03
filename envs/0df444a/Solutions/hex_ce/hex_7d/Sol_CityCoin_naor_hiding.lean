-- Prove2me | solution 1 for CityCoin.naor_hiding
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T02:16:08.528619+00:00
-- url     : https://prove2.me/submissions/d8fd31ce-7a96-4c3f-a401-2b8bc556418b

import Mathlib
import Definitions.hex_0f.hex_cd.Def_CityCoin

-- ===== Basic =====

namespace CityCoin

open Finset

/-- indicator as a real. -/
noncomputable def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, (if E w then (1:ℝ) else 0)) / (Fintype.card Ω : ℝ) := by
  classical
  unfold prob
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext; simp

lemma prob_congr {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

/-- probability is invariant under an equivalence of sample spaces. -/
lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

end CityCoin

-- ===== Naor =====

namespace CityCoin

open Finset

theorem naor_hiding' {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    [AddCommGroup V] (G : S → V) (A : Receiver (naor G)) :
    advHide (naor G) A ≤ advPRG G (naorRed G A false) + advPRG G (naorRed G A true) := by
  classical
  set k : A.Ω → V := fun ω => A.key ω with hk
  have hU : prob (fun w : A.Ω × V => A.guess w.1 (w.2 + k w.1) = true) =
      prob (fun w : A.Ω × V => A.guess w.1 w.2 = true) := by
    let e : A.Ω × V ≃ A.Ω × V :=
      { toFun := fun w => (w.1, w.2 + k w.1)
        invFun := fun w => (w.1, w.2 - k w.1)
        left_inv := fun w => by simp
        right_inv := fun w => by simp }
    exact prob_equiv e (fun w => A.guess w.1 w.2 = true)
  have h0 : advPRG G (naorRed G A false) =
      |prob (fun w : A.Ω × S => A.guess w.1 (G w.2) = true) -
        prob (fun w : A.Ω × V => A.guess w.1 w.2 = true)| := rfl
  have h1 : advPRG G (naorRed G A true) =
      |prob (fun w : A.Ω × S => A.guess w.1 (G w.2 + k w.1) = true) -
        prob (fun w : A.Ω × V => A.guess w.1 (w.2 + k w.1) = true)| := rfl
  have hh : advHide (naor G) A =
      |prob (fun w : A.Ω × S => A.guess w.1 (G w.2) = true) -
        prob (fun w : A.Ω × S => A.guess w.1 (G w.2 + k w.1) = true)| := rfl
  rw [h0, h1, hh, hU]
  calc _ ≤ _ := abs_sub_le _ (prob (fun w : A.Ω × V => A.guess w.1 w.2 = true)) _
    _ = _ := by rw [abs_sub_comm (prob (fun w : A.Ω × V => A.guess w.1 w.2 = true))]

end CityCoin

-- ===== Bind =====

namespace CityCoin

open Finset

theorem naor_binding' {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    [AddCommGroup V] (G : S → V) (A : Committer (naor G)) :
    advBind (naor G) A ≤ (Fintype.card S : ℝ) ^ 2 / Fintype.card V := by
  classical
  let T : Finset (naor G).K := (univ : Finset (S × S)).image (fun p => (G p.1 - G p.2 : V))
  have hsub : (univ.filter (bindBreak (naor G) A)) ⊆ (univ : Finset A.Ω) ×ˢ T := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [Finset.mem_product]
    refine ⟨mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    rcases hw with ⟨⟨ρ0, -, h0⟩, ⟨ρ1, -, h1⟩⟩ | ⟨⟨ρ0, -, h0⟩, ⟨ρ1, -, h1⟩⟩
    · refine ⟨(ρ0, ρ1), mem_univ _, ?_⟩
      have : G ρ0 = G ρ1 + (show V from w.2) := by
        have := h0.trans h1.symm; simpa [naor] using this
      simp only; rw [this]; abel
    · refine ⟨(ρ1, ρ0), mem_univ _, ?_⟩
      have : G ρ0 + (show V from w.2) = G ρ1 := by
        have := h0.trans h1.symm; simpa [naor] using this
      simp only; rw [← this]; abel
  have hcard : ((univ.filter (bindBreak (naor G) A)).card : ℝ) ≤
      (Fintype.card A.Ω : ℝ) * (Fintype.card S : ℝ) ^ 2 := by
    have h1 := card_le_card hsub
    simp only [Finset.card_product, Finset.card_univ] at h1
    have h2 : T.card ≤ Fintype.card S * Fintype.card S := by
      calc T.card ≤ (univ : Finset (S × S)).card := card_image_le
        _ = _ := by simp
    have : (univ.filter (bindBreak (naor G) A)).card ≤
        Fintype.card A.Ω * (Fintype.card S * Fintype.card S) :=
      h1.trans (Nat.mul_le_mul_left _ h2)
    calc _ ≤ ((Fintype.card A.Ω * (Fintype.card S * Fintype.card S) : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = _ := by push_cast; ring
  unfold advBind prob
  rw [Fintype.card_prod]
  rcases Nat.eq_zero_or_pos (Fintype.card A.Ω) with hΩ | hΩ
  · simp [hΩ]; positivity
  · have hV : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hΩ' : (0:ℝ) < Fintype.card A.Ω := by exact_mod_cast hΩ
    have hK : Fintype.card (naor G).K = Fintype.card V := rfl
    rw [hK, div_le_div_iff₀ (by push_cast; positivity) hV]
    push_cast
    calc _ ≤ (Fintype.card A.Ω : ℝ) * (Fintype.card S : ℝ) ^ 2 * Fintype.card V := by
          gcongr
      _ = _ := by ring

end CityCoin

-- ===== Blum =====

namespace CityCoin

open Finset

theorem blum_receiver' (Cm : Commit) (A : Receiver Cm) :
    |prob (fun w : A.Ω × Bool × Cm.ρ => blumOutHonestCommitter Cm A w = true) - 1 / 2| =
      advHide Cm A / 2 := by
  classical
  set g : Bool → A.Ω × Cm.ρ → ℝ := fun a w =>
    if A.guess w.1 (Cm.com (A.key w.1) a w.2) = true then 1 else 0 with hg
  set N : ℝ := (Fintype.card A.Ω : ℝ) * Fintype.card Cm.ρ with hN
  have hNpos : 0 < N := by
    rw [hN]; have := Fintype.card_pos (α := A.Ω); have := Fintype.card_pos (α := Cm.ρ)
    positivity
  have hp : ∀ a, prob (fun w : A.Ω × Cm.ρ => A.guess w.1 (Cm.com (A.key w.1) a w.2) = true)
      = (∑ w, g a w) / N := by
    intro a
    rw [prob_eq_sum, Fintype.card_prod]; push_cast; rfl
  have hsum : (∑ w : A.Ω × Bool × Cm.ρ,
      (if blumOutHonestCommitter Cm A w = true then (1:ℝ) else 0)) =
      (∑ w, g false w) + (N - ∑ w, g true w) := by
    have h1 : ∀ w : A.Ω × Cm.ρ, (if blumOutHonestCommitter Cm A (w.1, false, w.2) = true
        then (1:ℝ) else 0) = g false w := by
      intro w; simp [blumOutHonestCommitter, hg]
    have h2 : ∀ w : A.Ω × Cm.ρ, (if blumOutHonestCommitter Cm A (w.1, true, w.2) = true
        then (1:ℝ) else 0) = 1 - g true w := by
      intro w; simp only [blumOutHonestCommitter, hg]
      by_cases h : A.guess w.1 (Cm.com (A.key w.1) true w.2) = true
      · simp [h]
      · simp at h; simp [h]
    have hN' : N = ∑ _w : A.Ω × Cm.ρ, (1:ℝ) := by
      rw [hN]; simp [Fintype.card_prod]
    rw [hN', ← Finset.sum_sub_distrib, add_comm]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro ω _; apply Finset.sum_congr rfl; intro ρ _
      exact h2 (ω, ρ)
    · apply Finset.sum_congr rfl; intro ω _; apply Finset.sum_congr rfl; intro ρ _
      exact h1 (ω, ρ)
  have hcard : (Fintype.card (A.Ω × Bool × Cm.ρ) : ℝ) = 2 * N := by
    rw [hN]; simp [Fintype.card_prod]; ring
  rw [prob_eq_sum, hsum, hcard]
  unfold advHide
  rw [hp false, hp true]
  rw [show (∑ w, g false w + (N - ∑ w, g true w)) / (2 * N) - 1 / 2 =
      ((∑ w, g false w) / N - (∑ w, g true w) / N) / 2 by field_simp; ring]
  rw [abs_div, abs_two]

end CityCoin

namespace CityCoin

open Finset

theorem blum_committer' (Cm : Commit) (A : Committer Cm) (β : Bool) :
    prob (blumWinsCommitter Cm A β) ≤ 1 / 2 + advBind Cm A / 2 := by
  classical
  set M : ℝ := (Fintype.card A.Ω : ℝ) * Fintype.card Cm.K with hM
  have hMpos : 0 < M := by
    rw [hM]; have := Fintype.card_pos (α := A.Ω); have := Fintype.card_pos (α := Cm.K)
    positivity
  have hpt : ∀ w : A.Ω × Cm.K,
      (if blumWinsCommitter Cm A β (w.1, w.2, true) then (1:ℝ) else 0) +
      (if blumWinsCommitter Cm A β (w.1, w.2, false) then (1:ℝ) else 0) ≤
      1 + (if bindBreak Cm A w then (1:ℝ) else 0) := by
    intro w
    by_cases h1 : blumWinsCommitter Cm A β (w.1, w.2, true)
    · by_cases h0 : blumWinsCommitter Cm A β (w.1, w.2, false)
      · have hb : bindBreak Cm A w := by
          obtain ⟨a1, v1, x1⟩ := h1
          obtain ⟨a0, v0, x0⟩ := h0
          simp only at v1 v0 x1 x0
          cases β <;> cases a0 <;> cases a1 <;> simp at x0 x1
          · exact Or.inl ⟨v0, v1⟩
          · exact Or.inr ⟨v0, v1⟩
        simp [h1, h0, hb]
      · simp only [h1, h0, if_true, if_false]
        split_ifs <;> norm_num
    · simp only [h1, if_false]
      split_ifs <;> norm_num
  have hsum : (∑ w : A.Ω × Cm.K × Bool,
      (if blumWinsCommitter Cm A β w then (1:ℝ) else 0)) ≤
      M + ∑ w : A.Ω × Cm.K, (if bindBreak Cm A w then (1:ℝ) else 0) := by
    have hM' : M = ∑ _w : A.Ω × Cm.K, (1:ℝ) := by rw [hM]; simp [Fintype.card_prod]
    rw [hM', ← Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun w : A.Ω × Cm.K => _)]
    apply Finset.sum_le_sum; intro ω _
    rw [Fintype.sum_prod_type (f := fun w : Cm.K × Bool => _)]
    apply Finset.sum_le_sum; intro k _
    rw [Fintype.sum_bool]
    exact hpt (ω, k)
  have hcard : (Fintype.card (A.Ω × Cm.K × Bool) : ℝ) = 2 * M := by
    rw [hM]; simp [Fintype.card_prod]; ring
  rw [prob_eq_sum, hcard]
  unfold advBind
  rw [prob_eq_sum, Fintype.card_prod]
  push_cast
  rw [← hM]
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 2 + (∑ w : A.Ω × Cm.K, (if bindBreak Cm A w then (1:ℝ) else 0)) / M / 2) *
      (2 * M) = M + ∑ w : A.Ω × Cm.K, (if bindBreak Cm A w then (1:ℝ) else 0) := by
    field_simp
  rw [this]; exact hsum

end CityCoin

-- ===== CleveRun =====

namespace CityCoin

namespace Protocol

variable (P : Protocol)

lemma trans_length (a : P.RA) (b : P.RB) (k : ℕ) : (P.trans a b k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trans, ih]

lemma trans_take (a : P.RA) (b : P.RB) (j k : ℕ) (h : j ≤ k) :
    (P.trans a b k).take j = P.trans a b j := by
  induction k with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · rw [trans, List.take_append_of_le_length (by rw [trans_length]; omega)]
      exact ih (by omega)
    · have : j = k + 1 := le_antisymm h hj
      subst this
      exact List.take_of_length_le (by rw [trans_length])

lemma trans_succ_A (a : P.RA) (b : P.RB) (k : ℕ) (h : k % 2 = 0) :
    P.trans a b (k + 1) = P.trans a b k ++ [P.msgA a (P.trans a b k)] := by
  simp [trans, h]

lemma trans_succ_B (a : P.RA) (b : P.RB) (k : ℕ) (h : k % 2 = 1) :
    P.trans a b (k + 1) = P.trans a b k ++ [P.msgB b (P.trans a b k)] := by
  simp [trans, h]

/-- backup of the sender of the `j`-th message (1-based) after `j` messages; `j = 0`: `B`. -/
def sv (a : P.RA) (b : P.RB) (j : ℕ) : Bool :=
  if j % 2 = 1 then P.outA a (P.trans a b j) else P.outB b (P.trans a b j)

lemma find_single (p : ℕ → Bool) (i : ℕ) (hp : ∀ k, p k = true → k = i) (r : ℕ) :
    (List.range r).find? p = if i < r ∧ p i = true then some i else none := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.find?_append, ih]
    by_cases hi : i < r
    · by_cases hpi : p i = true
      · simp [hi, hpi, show i < r + 1 by omega]
      · simp only [hi, hpi, true_and, if_false, Option.none_or]
        rw [List.find?_singleton]
        have : p r = false := by
          by_contra hc; simp at hc; have := hp r hc; omega
        simp [this, hpi]
    · simp only [hi, false_and, if_false, Option.none_or]
      rw [List.find?_singleton]
      by_cases hir : i = r
      · subst hir; by_cases hpi : p i = true <;> simp [hpi]
      · have : p r = false := by
          by_contra hc; simp at hc; have := hp r hc; omega
        simp [this]; omega

lemma runA_single (r : ℕ) (ab : P.RA → List P.M → Bool) (a : P.RA) (b : P.RB) (i : ℕ)
    (hp : ∀ k, (k % 2 == 0 && ab a (P.trans a b k)) = true → k = i) :
    P.runA r ab a b = if i < r ∧ (i % 2 == 0 && ab a (P.trans a b i)) = true
      then P.outB b (P.trans a b i) else P.outB b (P.trans a b r) := by
  unfold runA
  rw [find_single _ i hp]
  split_ifs <;> rfl

lemma runB_single (r : ℕ) (ab : P.RB → List P.M → Bool) (a : P.RA) (b : P.RB) (i : ℕ)
    (hp : ∀ k, (k % 2 == 1 && ab b (P.trans a b k)) = true → k = i) :
    P.runB r ab a b = if i < r ∧ (i % 2 == 1 && ab b (P.trans a b i)) = true
      then P.outA a (P.trans a b i) else P.outA a (P.trans a b r) := by
  unfold runB
  rw [find_single _ i hp]
  split_ifs <;> rfl

lemma sv_r_A {r : ℕ} (hP : P.Agree r) (a : P.RA) (b : P.RB) :
    P.outA a (P.trans a b r) = P.sv a b r := by
  unfold sv; split_ifs
  · rfl
  · exact hP a b

lemma sv_r_B {r : ℕ} (hP : P.Agree r) (a : P.RA) (b : P.RB) :
    P.outB b (P.trans a b r) = P.sv a b r := by
  unfold sv; split_ifs
  · exact (hP a b).symm
  · rfl

/-- output under `attV i β` -/
lemma run_V (r i : ℕ) (hi : i < r) (hP : P.Agree r) (β : Bool) (a : P.RA) (b : P.RB) :
    (if i % 2 = 0 then P.runA r (P.attVA i β) a b else P.runB r (P.attVB i β) a b) =
      if P.sv a b (i + 1) ≠ β then P.sv a b i else P.sv a b r := by
  split_ifs with hpar hne hne
  · rw [P.runA_single r _ a b i (by
      intro k hk; simp [attVA, trans_length] at hk; exact hk.2.1)]
    rw [if_pos]
    · unfold sv; simp [hpar]
    · refine ⟨hi, ?_⟩
      simp only [attVA, trans_length, hpar]
      rw [← trans_succ_A P a b i hpar]
      have : P.sv a b (i + 1) = P.outA a (P.trans a b (i + 1)) := by
        unfold sv; simp [show (i + 1) % 2 = 1 by omega]
      rw [← this]; simpa using hne
  · rw [P.runA_single r _ a b i (by
      intro k hk; simp [attVA, trans_length] at hk; exact hk.2.1)]
    rw [if_neg]
    · exact P.sv_r_B hP a b
    · rintro ⟨-, h⟩
      simp only [attVA, trans_length, hpar] at h
      rw [← trans_succ_A P a b i hpar] at h
      have : P.sv a b (i + 1) = P.outA a (P.trans a b (i + 1)) := by
        unfold sv; simp [show (i + 1) % 2 = 1 by omega]
      rw [← this] at h; simp at h; exact hne h
  · have hpar' : i % 2 = 1 := by omega
    rw [P.runB_single r _ a b i (by
      intro k hk; simp [attVB, trans_length] at hk; exact hk.2.1)]
    rw [if_pos]
    · unfold sv; simp [hpar']
    · refine ⟨hi, ?_⟩
      simp only [attVB, trans_length, hpar']
      rw [← trans_succ_B P a b i hpar']
      have : P.sv a b (i + 1) = P.outB b (P.trans a b (i + 1)) := by
        unfold sv; simp [show (i + 1) % 2 = 0 by omega]
      rw [← this]; simpa using hne
  · have hpar' : i % 2 = 1 := by omega
    rw [P.runB_single r _ a b i (by
      intro k hk; simp [attVB, trans_length] at hk; exact hk.2.1)]
    rw [if_neg]
    · exact P.sv_r_A hP a b
    · rintro ⟨-, h⟩
      simp only [attVB, trans_length, hpar'] at h
      rw [← trans_succ_B P a b i hpar'] at h
      have : P.sv a b (i + 1) = P.outB b (P.trans a b (i + 1)) := by
        unfold sv; simp [show (i + 1) % 2 = 0 by omega]
      rw [← this] at h; simp at h; exact hne h

/-- output under `attW i β` -/
lemma run_W (r i : ℕ) (hi : i + 1 < r) (hP : P.Agree r) (β : Bool) (a : P.RA) (b : P.RB) :
    (if i % 2 = 0 then P.runA r (P.attWA i β) a b else P.runB r (P.attWB i β) a b) =
      if P.sv a b (i + 1) = β then P.sv a b (i + 2) else P.sv a b r := by
  have hlt : i + 1 ≤ i + 2 := by omega
  by_cases hpar : i % 2 = 0
  · rw [if_pos hpar, P.runA_single r _ a b (i + 2) (by
      intro k hk; simp [attWA, trans_length] at hk; exact hk.2.1)]
    have hsv : P.outA a ((P.trans a b (i + 2)).take (i + 1)) = P.sv a b (i + 1) := by
      rw [trans_take P a b _ _ hlt]; unfold sv; simp [show (i + 1) % 2 = 1 by omega]
    have hcond : ((i + 2) % 2 == 0 && P.attWA i β a (P.trans a b (i + 2))) =
        (P.sv a b (i + 1) == β) := by
      simp only [attWA, trans_length, hsv]; simp [show (i + 2) % 2 = 0 by omega]
    rw [hcond]
    rcases Nat.lt_or_ge (i + 2) r with h2 | h2
    · by_cases hb : P.sv a b (i + 1) = β
      · rw [if_pos ⟨h2, by simp [hb]⟩, if_pos hb]
        unfold sv; simp [show (i + 2) % 2 = 0 by omega]
      · rw [if_neg (by rintro ⟨-, h⟩; simp at h; exact hb h), if_neg hb]
        exact P.sv_r_B hP a b
    · have hr : r = i + 2 := by omega
      rw [if_neg (by omega), P.sv_r_B hP a b, hr]
      split_ifs <;> rfl
  · have hpar' : i % 2 = 1 := by omega
    rw [if_neg hpar, P.runB_single r _ a b (i + 2) (by
      intro k hk; simp [attWB, trans_length] at hk; exact hk.2.1)]
    have hsv : P.outB b ((P.trans a b (i + 2)).take (i + 1)) = P.sv a b (i + 1) := by
      rw [trans_take P a b _ _ hlt]; unfold sv; simp [show (i + 1) % 2 = 0 by omega]
    have hcond : ((i + 2) % 2 == 1 && P.attWB i β b (P.trans a b (i + 2))) =
        (P.sv a b (i + 1) == β) := by
      simp only [attWB, trans_length, hsv]; simp [show (i + 2) % 2 = 1 by omega]
    rw [hcond]
    rcases Nat.lt_or_ge (i + 2) r with h2 | h2
    · by_cases hb : P.sv a b (i + 1) = β
      · rw [if_pos ⟨h2, by simp [hb]⟩, if_pos hb]
        unfold sv; simp [show (i + 2) % 2 = 1 by omega]
      · rw [if_neg (by rintro ⟨-, h⟩; simp at h; exact hb h), if_neg hb]
        exact P.sv_r_A hP a b
    · have hr : r = i + 2 := by omega
      rw [if_neg (by omega), P.sv_r_A hP a b, hr]
      split_ifs <;> rfl

lemma run_start (r : ℕ) (hr : 0 < r) (a : P.RA) (b : P.RB) :
    P.runA r P.attStart a b = P.outB b [] := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  unfold runA
  rw [List.range_succ_eq_map, List.find?_cons]
  simp [attStart, trans]

end Protocol

end CityCoin

-- ===== CleveSum =====

namespace CityCoin

open Finset

namespace Protocol

/-- real indicator of equality of bits -/
def I (x y : Bool) : ℝ := if x = y then 1 else 0

lemma I_comm (x y : Bool) : I x y = I y x := by cases x <;> cases y <;> rfl

lemma I_self (x : Bool) : I x x = 1 := by cases x <;> rfl

lemma ptV (x y z : Bool) :
    I (if x ≠ false then y else z) false + I (if x ≠ true then y else z) true =
      1 + (I x z - I x y) := by
  cases x <;> cases y <;> cases z <;> norm_num [I]

lemma ptW (x y z : Bool) :
    I (if x = false then y else z) false + I (if x = true then y else z) true =
      1 + (I x y - I x z) := by
  cases x <;> cases y <;> cases z <;> norm_num [I]

/-- telescoping identity -/
lemma telescope (f : ℕ → Bool) (r : ℕ) (hr : 0 < r) :
    (∑ i ∈ range r, (I (f (i + 1)) (f r) - I (f (i + 1)) (f i))) +
      ∑ i ∈ range (r - 1), (I (f (i + 1)) (f (i + 2)) - I (f (i + 1)) (f r)) =
      1 - I (f 1) (f 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ, I_self]
  have htel : ∑ i ∈ range n, (I (f (i + 2)) (f (i + 1)) - I (f (i + 1)) (f i)) =
      I (f (n + 1)) (f n) - I (f 1) (f 0) := by
    have := Finset.sum_range_sub (fun i => I (f (i + 1)) (f i)) n
    simpa using this
  have e1 : ∑ i ∈ range n, (I (f (i + 1)) (f (n + 1)) - I (f (i + 1)) (f i)) +
      (1 - I (f (n + 1)) (f n)) +
      ∑ i ∈ range n, (I (f (i + 1)) (f (i + 2)) - I (f (i + 1)) (f (n + 1))) =
      ∑ i ∈ range n, (I (f (i + 2)) (f (i + 1)) - I (f (i + 1)) (f i)) +
      (1 - I (f (n + 1)) (f n)) := by
    rw [add_right_comm, ← sum_add_distrib]
    congr 1
    congr 1
    funext i
    rw [I_comm (f (i + 1)) (f (i + 2))]; ring
  rw [e1, htel]; ring

variable (P : Protocol)

/-- bias lower bound via a target bit -/
lemma bias_ge (O : P.RA × P.RB → Bool) (β : Bool) :
    (∑ w, I (O w) β) / (Fintype.card (P.RA × P.RB) : ℝ) - 1 / 2 ≤
      |prob (fun w : P.RA × P.RB => O w = true) - 1 / 2| := by
  classical
  have hN : (0 : ℝ) < Fintype.card (P.RA × P.RB) := by exact_mod_cast Fintype.card_pos
  rw [prob_eq_sum]
  cases β
  · have : ∑ w, I (O w) false =
        (Fintype.card (P.RA × P.RB) : ℝ) - ∑ w, (if O w = true then (1:ℝ) else 0) := by
      rw [← Finset.card_univ, ← nsmul_one, ← sum_const, ← sum_sub_distrib]
      apply sum_congr rfl; intro w _; cases O w <;> norm_num [I]
    rw [this, sub_div, div_self hN.ne']
    calc _ = -((∑ w, (if O w = true then (1:ℝ) else 0)) / (Fintype.card (P.RA × P.RB) : ℝ)
          - 1 / 2) := by ring
      _ ≤ _ := neg_le_abs _
  · have : ∑ w, I (O w) true = ∑ w, (if O w = true then (1:ℝ) else 0) := by
      apply sum_congr rfl; intro w _; cases O w <;> norm_num [I]
    rw [this]; exact le_abs_self _

end Protocol

end CityCoin

-- ===== CleveMain =====

namespace CityCoin

open Finset

namespace Protocol

variable (P : Protocol)

lemma start_bound (r : ℕ) (hr : 0 < r) :
    (∑ w : P.RA × P.RB, I (P.sv w.1 w.2 1) (P.sv w.1 w.2 0)) /
        (Fintype.card (P.RA × P.RB) : ℝ) ≤ 1 / 2 + P.biasA r P.attStart := by
  classical
  set X : P.RA → ℝ := fun a => if P.outA a [P.msgA a []] = true then 1 else 0 with hX
  set Y : P.RB → ℝ := fun b => if P.outB b [] = true then 1 else 0 with hY
  set NA : ℝ := (Fintype.card P.RA : ℝ) with hNAdef
  set NB : ℝ := (Fintype.card P.RB : ℝ) with hNBdef
  have hNA : 0 < NA := by rw [hNAdef]; exact_mod_cast Fintype.card_pos
  have hNB : 0 < NB := by rw [hNBdef]; exact_mod_cast Fintype.card_pos
  have hsv1 : ∀ a b, P.sv a b 1 = P.outA a [P.msgA a []] := by
    intro a b; simp [sv, trans]
  have hsv0 : ∀ a b, P.sv a b 0 = P.outB b [] := by
    intro a b; simp [sv, trans]
  have hpt : ∀ a b, I (P.sv a b 1) (P.sv a b 0) = X a * Y b + (1 - X a) * (1 - Y b) := by
    intro a b; rw [hsv1, hsv0, hX, hY]
    have key : ∀ u v : Bool, I u v = (if u = true then (1:ℝ) else 0) * (if v = true then 1 else 0)
        + (1 - if u = true then (1:ℝ) else 0) * (1 - if v = true then 1 else 0) := by
      intro u v; cases u <;> cases v <;> norm_num [I]
    exact key _ _
  have hsum : ∑ w : P.RA × P.RB, I (P.sv w.1 w.2 1) (P.sv w.1 w.2 0) =
      (∑ a, X a) * (∑ b, Y b) + (∑ a, (1 - X a)) * (∑ b, (1 - Y b)) := by
    rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro a _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro b _
    exact hpt a b
  have h1X : ∑ a, (1 - X a) = NA - ∑ a, X a := by
    rw [sum_sub_distrib]; simp [NA]
  have h1Y : ∑ b, (1 - Y b) = NB - ∑ b, Y b := by
    rw [sum_sub_distrib]; simp [NB]
  have hXle : 0 ≤ ∑ a, X a ∧ ∑ a, X a ≤ NA := by
    constructor
    · apply sum_nonneg; intro a _; simp only [hX]; split_ifs <;> norm_num
    · calc ∑ a, X a ≤ ∑ _a : P.RA, (1:ℝ) := by
            apply sum_le_sum; intro a _; simp only [hX]; split_ifs <;> norm_num
        _ = NA := by simp [NA]
  have hq : prob (fun w : P.RA × P.RB => P.outB w.2 [] = true) = (∑ b, Y b) / NB := by
    rw [prob_eq_sum, Fintype.card_prod, Fintype.sum_prod_type]
    have : (∑ _a : P.RA, ∑ b : P.RB, (if P.outB b [] = true then (1:ℝ) else 0)) =
        NA * ∑ b, Y b := by
      rw [sum_const, card_univ, nsmul_eq_mul, hNAdef]
    rw [this]
    push_cast
    rw [← hNAdef, ← hNBdef]
    field_simp
  have hbias : P.biasA r P.attStart = |(∑ b, Y b) / NB - 1 / 2| := by
    unfold biasA
    have : prob (fun w : P.RA × P.RB => P.runA r P.attStart w.1 w.2 = true) =
        prob (fun w : P.RA × P.RB => P.outB w.2 [] = true) := by
      apply prob_congr; intro w; rw [run_start P r hr]
    rw [this, hq]
  rw [hsum, h1X, h1Y, hbias, Fintype.card_prod]
  push_cast
  rw [← hNAdef, ← hNBdef]
  set p := (∑ a, X a) / NA with hp
  set q := (∑ b, Y b) / NB with hq'
  have hp0 : 0 ≤ p := div_nonneg hXle.1 hNA.le
  have hp1 : p ≤ 1 := (div_le_one hNA).mpr hXle.2
  have e : ((∑ a, X a) * (∑ b, Y b) + (NA - ∑ a, X a) * (NB - ∑ b, Y b)) / (NA * NB)
      = 1 / 2 + (2 * p - 1) * (q - 1 / 2) := by
    rw [hp, hq']; field_simp; ring
  rw [e]
  have : (2 * p - 1) * (q - 1 / 2) ≤ |q - 1 / 2| := by
    calc (2 * p - 1) * (q - 1 / 2) ≤ |(2 * p - 1) * (q - 1 / 2)| := le_abs_self _
      _ = |2 * p - 1| * |q - 1 / 2| := abs_mul _ _
      _ ≤ 1 * |q - 1 / 2| := by
          gcongr; rw [abs_le]; constructor <;> linarith
      _ = _ := one_mul _
  linarith

lemma pair_bias (O : Bool → P.RA × P.RB → Bool) :
    (∑ w, I (O false w) false + ∑ w, I (O true w) true) /
        (Fintype.card (P.RA × P.RB) : ℝ) - 1 ≤
      |prob (fun w : P.RA × P.RB => O false w = true) - 1 / 2| +
      |prob (fun w : P.RA × P.RB => O true w = true) - 1 / 2| := by
  have h0 := P.bias_ge (O false) false
  have h1 := P.bias_ge (O true) true
  rw [add_div]; linarith

lemma hV (r i : ℕ) (hi : i < r) (hP : P.Agree r) :
    (∑ w : P.RA × P.RB, (I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 r) -
        I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 i))) /
        (Fintype.card (P.RA × P.RB) : ℝ) ≤ P.biasV r i false + P.biasV r i true := by
  have hb : ∀ β, P.biasV r i β = |prob (fun w : P.RA × P.RB =>
      (if P.sv w.1 w.2 (i + 1) ≠ β then P.sv w.1 w.2 i else P.sv w.1 w.2 r) = true) - 1 / 2| := by
    intro β
    rw [← prob_congr _ _ (fun w => by rw [← run_V P r i hi hP β w.1 w.2])]
    unfold biasV biasA biasB; split_ifs <;> rfl
  rw [hb false, hb true]
  refine le_trans (le_of_eq ?_) (P.pair_bias (fun β w =>
    if P.sv w.1 w.2 (i + 1) ≠ β then P.sv w.1 w.2 i else P.sv w.1 w.2 r))
  have hN : (0 : ℝ) < Fintype.card (P.RA × P.RB) := by exact_mod_cast Fintype.card_pos
  rw [← sum_add_distrib]
  simp only [ptV, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp
  ring

lemma hW (r i : ℕ) (hi : i + 1 < r) (hP : P.Agree r) :
    (∑ w : P.RA × P.RB, (I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 (i + 2)) -
        I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 r))) /
        (Fintype.card (P.RA × P.RB) : ℝ) ≤ P.biasW r i false + P.biasW r i true := by
  have hb : ∀ β, P.biasW r i β = |prob (fun w : P.RA × P.RB =>
      (if P.sv w.1 w.2 (i + 1) = β then P.sv w.1 w.2 (i + 2) else P.sv w.1 w.2 r) = true)
        - 1 / 2| := by
    intro β
    rw [← prob_congr _ _ (fun w => by rw [← run_W P r i hi hP β w.1 w.2])]
    unfold biasW biasA biasB; split_ifs <;> rfl
  rw [hb false, hb true]
  refine le_trans (le_of_eq ?_) (P.pair_bias (fun β w =>
    if P.sv w.1 w.2 (i + 1) = β then P.sv w.1 w.2 (i + 2) else P.sv w.1 w.2 r))
  have hN : (0 : ℝ) < Fintype.card (P.RA × P.RB) := by exact_mod_cast Fintype.card_pos
  rw [← sum_add_distrib]
  simp only [ptW, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp
  ring

theorem cleve_sum' (r : ℕ) (hr : 0 < r) (hP : P.Agree r) :
    1 / 2 ≤ P.biasA r P.attStart +
      (∑ i ∈ Finset.range r, (P.biasV r i false + P.biasV r i true)) +
      ∑ i ∈ Finset.range (r - 1), (P.biasW r i false + P.biasW r i true) := by
  set N : ℝ := (Fintype.card (P.RA × P.RB) : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have sV := Finset.sum_le_sum (fun i (hi : i ∈ range r) => P.hV r i (mem_range.mp hi) hP)
  have sW := Finset.sum_le_sum (fun i (hi : i ∈ range (r - 1)) =>
    P.hW r i (by have := mem_range.mp hi; omega) hP)
  have st := P.start_bound r hr
  rw [← hNdef] at sV sW st
  rw [← sum_div, sum_comm] at sV
  rw [← sum_div, sum_comm] at sW
  have tel : ∀ w : P.RA × P.RB,
      (∑ i ∈ range r, (I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 r) -
        I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 i))) +
      ∑ i ∈ range (r - 1), (I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 (i + 2)) -
        I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 r)) =
      1 - I (P.sv w.1 w.2 1) (P.sv w.1 w.2 0) :=
    fun w => telescope (P.sv w.1 w.2) r hr
  have htot : (∑ w : P.RA × P.RB, (∑ i ∈ range r, (I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 r) -
        I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 i)))) / N +
      (∑ w : P.RA × P.RB, ∑ i ∈ range (r - 1), (I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 (i + 2)) -
        I (P.sv w.1 w.2 (i + 1)) (P.sv w.1 w.2 r))) / N =
      1 - (∑ w : P.RA × P.RB, I (P.sv w.1 w.2 1) (P.sv w.1 w.2 0)) / N := by
    rw [← add_div, ← sum_add_distrib, Finset.sum_congr rfl (fun w _ => tel w),
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hNdef]
    field_simp
  linarith

end Protocol

end CityCoin

namespace CityCoin

open Finset

theorem cleve' (P : Protocol) (r : ℕ) (hr : 0 < r) (hP : P.Agree r) :
    (∃ ab : P.RA → List P.M → Bool, 1 / (8 * (r : ℝ) - 2) ≤ P.biasA r ab) ∨
      (∃ ab : P.RB → List P.M → Bool, 1 / (8 * (r : ℝ) - 2) ≤ P.biasB r ab) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hA, hB⟩ := hcon
  set c : ℝ := 1 / (8 * (r : ℝ) - 2) with hc
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hV : ∀ i β, P.biasV r i β < c := by
    intro i β; unfold Protocol.biasV; split_ifs
    · exact hA _
    · exact hB _
  have hW : ∀ i β, P.biasW r i β < c := by
    intro i β; unfold Protocol.biasW; split_ifs
    · exact hA _
    · exact hB _
  have s1 : ∑ i ∈ range r, (P.biasV r i false + P.biasV r i true) ≤ r * (2 * c) := by
    calc _ ≤ ∑ _i ∈ range r, (2 * c) := by
          apply sum_le_sum; intro i _; linarith [hV i false, hV i true]
      _ = _ := by simp
  have s2 : ∑ i ∈ range (r - 1), (P.biasW r i false + P.biasW r i true) ≤
      ((r - 1 : ℕ) : ℝ) * (2 * c) := by
    calc _ ≤ ∑ _i ∈ range (r - 1), (2 * c) := by
          apply sum_le_sum; intro i _; linarith [hW i false, hW i true]
      _ = _ := by simp
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at s2
  have hsum := P.cleve_sum' r hr hP
  have h0 := hA P.attStart
  have hkey : c * (8 * (r : ℝ) - 2) = 1 := by
    rw [hc]; exact one_div_mul_cancel (by linarith)
  nlinarith

end CityCoin

theorem solution {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    [AddCommGroup V] (G : S → V) (A : CityCoin.Receiver (CityCoin.naor G)) :
    CityCoin.advHide (CityCoin.naor G) A ≤ CityCoin.advPRG G (CityCoin.naorRed G A false) + CityCoin.advPRG G (CityCoin.naorRed G A true) :=
  CityCoin.naor_hiding' G A

#print axioms solution
