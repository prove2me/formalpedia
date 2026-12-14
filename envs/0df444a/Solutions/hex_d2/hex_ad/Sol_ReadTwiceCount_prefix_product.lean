-- Prove2me | solution 1 for ReadTwiceCount.prefix_product
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:55.558508+00:00
-- url     : https://prove2.me/submissions/48375522-e97a-4901-9ec0-aef3e0de1d23

import Mathlib
import Definitions.hex_e6.hex_12.Def_ReadTwiceCount_stateDesc

open ReadTwiceCount

variable {M : ℕ}

private def stepFactor (G : Formula M) (x : Lit M) : Factor M :=
  match findOcc G x.1 with
  | none => .free
  | some z => .input (if z.2 = x.2 then .EQ else .NEQ) G z

private lemma factors_cons (G : Formula M) (x : Lit M) (xs : List (Lit M)) :
    prefixFactors G (x :: xs) = stepFactor G x :: prefixFactors (G.pinFalse x) xs := by
  rw [prefixFactors, stepFactor]
  cases findOcc G x.1 <;> rfl

private lemma pin_occ_le (G : Formula M) (x : Lit M) (w : Fin M) :
    (G.pinFalse x).occ w ≤ G.occ w := by
  unfold Formula.occ
  rw [← List.countP_flatten, ← List.countP_flatten]
  apply List.Sublist.countP_le
  simp only [Formula.pinFalse, ← List.filter_flatten]
  exact List.filter_sublist.trans List.filter_sublist.flatten

private lemma factors_dangling (G : Formula M) (xs : List (Lit M))
    (ho : ∀ x ∈ xs, G.occ x.1 ≤ 1) :
    ∀ f ∈ prefixFactors G xs, ∀ (lbl : Label) (F : Formula M) (z : Lit M),
      f = Factor.input lbl F z → IsDangling F z := by
  induction xs generalizing G with
  | nil => simp [prefixFactors]
  | cons x xs ih =>
    rw [factors_cons]
    intro f hf lbl F z he
    rcases List.mem_cons.mp hf with h | h
    · rw [h, stepFactor] at he
      cases hf : findOcc G x.1 with
      | none => simp [hf] at he
      | some y =>
        rw [hf] at he
        injection he with _ hG hy
        subst F z
        unfold findOcc at hf
        have hv : y.1 = x.1 := by simpa using List.find?_some hf
        refine ⟨?_, fun _ => List.mem_flatten.mp (List.mem_of_find?_eq_some hf)⟩
        rw [hv]
        exact ho x List.mem_cons_self
    · exact ih (G.pinFalse x) (fun y hy =>
        (pin_occ_le G x y.1).trans (ho y (List.mem_cons_of_mem x hy))) f h lbl F z he

private lemma occ_after_erase (H : Formula M) (hRT : ReadTwice H)
    (i : ℕ) (hi : i < H.clauses.length) (x : Lit M) (hx : x ∈ H.clauses[i]) :
    (Formula.mk (H.clauses.eraseIdx i)).occ x.1 ≤ 1 := by
  let c := fun C : List (Lit M) => C.countP fun l => l.1 = x.1
  have hc : 0 < c H.clauses[i] := List.countP_pos_iff.mpr ⟨x, hx, by simp⟩
  have hs : ((H.clauses.eraseIdx i).map c).sum + c H.clauses[i] =
      (H.clauses.map c).sum := by
    have hd := List.take_append_drop i H.clauses
    rw [List.drop_eq_getElem_cons hi] at hd
    have he := congrArg (fun cs : List (List (Lit M)) => (cs.map c).sum) hd
    rw [List.eraseIdx_eq_take_drop_succ]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at he ⊢
    omega
  have ht : (H.clauses.map c).sum ≤ 2 := hRT x.1
  change ((H.clauses.eraseIdx i).map c).sum ≤ 1
  omega

private lemma other_nodup (H : Formula M) (h : Lit M) (hN : Normalized H)
    (hi : danglingIdx H h < H.clauses.length) :
    ((otherLits H h).map Prod.fst).Nodup := by
  unfold otherLits
  rw [List.getD_eq_getElem _ _ hi]
  obtain ⟨hd, hn⟩ := hN _ (List.getElem_mem hi)
  apply List.Nodup.map_on _ (hd.erase h)
  rintro ⟨v, a⟩ ha ⟨w, b⟩ hb (e : v = w)
  subst w
  have h₁ := List.mem_of_mem_erase ha
  have h₂ := List.mem_of_mem_erase hb
  cases a <;> cases b
  · rfl
  · exact (hn v ⟨h₂, h₁⟩).elim
  · exact (hn v ⟨h₁, h₂⟩).elim
  · rfl

private lemma eval_pin (G : Formula M) (x : Lit M) (σ : Fin M → Bool) :
    (G.pinFalse x).eval σ = true ↔ G.eval (Function.update σ x.1 (!x.2)) = true := by
  simp only [Formula.eval, Formula.pinFalse, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · intro hs C hC
    by_cases hc : (x.1, !x.2) ∈ C
    · exact ⟨_, hc, Function.update_self _ _ _⟩
    obtain ⟨y, hy, hσ⟩ := hs _ (List.mem_map.mpr
      ⟨C, List.mem_filter.mpr ⟨hC, decide_eq_true hc⟩, rfl⟩)
    obtain ⟨hyC, hyx⟩ := List.mem_filter.mp hy
    have hne : y.1 ≠ x.1 := by
      intro he
      have hsign : y.2 ≠ x.2 := fun e => of_decide_eq_true hyx (Prod.ext he e)
      exact hc ((Prod.ext he (Bool.eq_not_of_ne hsign) : y = (x.1, !x.2)) ▸ hyC)
    exact ⟨y, hyC, (Function.update_of_ne hne _ _).trans hσ⟩
  · intro hs D hD
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hD
    obtain ⟨hC, hc⟩ := List.mem_filter.mp hC
    obtain ⟨y, hy, hσ⟩ := hs C hC
    have hne : y.1 ≠ x.1 := by
      intro he
      rw [he, Function.update_self] at hσ
      exact of_decide_eq_true hc ((Prod.ext he hσ.symm : y = (x.1, !x.2)) ▸ hy)
    refine ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true (fun e => hne (congrArg Prod.fst e))⟩, ?_⟩
    rwa [Function.update_of_ne hne] at hσ

private def prefixSet (G : Formula M) (xs : List (Lit M)) : Finset (Fin M → Bool) :=
  Finset.univ.filter fun σ => G.eval σ = true ∧ ∀ x ∈ xs, σ x.1 ≠ x.2

private lemma mem_prefixSet (G : Formula M) (xs : List (Lit M)) (σ : Fin M → Bool) :
    σ ∈ prefixSet G xs ↔ G.eval σ = true ∧ ∀ x ∈ xs, σ x.1 ≠ x.2 := by
  simp [prefixSet]

private lemma mem_pin (G : Formula M) (x : Lit M) (xs : List (Lit M))
    (hn : x.1 ∉ xs.map Prod.fst) (σ : Fin M → Bool) :
    σ ∈ prefixSet (G.pinFalse x) xs ↔
      Function.update σ x.1 (!x.2) ∈ prefixSet G (x :: xs) := by
  have hu (y : Lit M) (hy : y ∈ xs) :
      Function.update σ x.1 (!x.2) y.1 = σ y.1 :=
    Function.update_of_ne (fun e => hn (List.mem_map.mpr ⟨y, hy, e⟩)) _ _
  rw [mem_prefixSet, mem_prefixSet, eval_pin, List.forall_mem_cons]
  simp only [Function.update_self, ne_eq, Bool.not_eq_self, not_false_eq_true, true_and]
  exact and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => by rw [hu y hy]

-- Retaining the pinned variable gives two copies of each constrained assignment.
private lemma card_pin (G : Formula M) (x : Lit M) (xs : List (Lit M))
    (hn : x.1 ∉ xs.map Prod.fst) :
    (prefixSet (G.pinFalse x) xs).card = 2 * (prefixSet G (x :: xs)).card := by
  have fix (τ : Fin M → Bool) (ht : τ ∈ prefixSet G (x :: xs)) :
      Function.update τ x.1 (!x.2) = τ := by
    have hf := ((mem_prefixSet _ _ _).mp ht).2 x List.mem_cons_self
    rw [← Bool.eq_not_of_ne hf, Function.update_eq_self]
  rw [← Fintype.card_bool, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_bij' (fun σ _ => (σ x.1, Function.update σ x.1 (!x.2)))
    (fun t _ => Function.update t.2 x.1 t.1) ?_ ?_ ?_ ?_
  · intro σ hs
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_pin G x xs hn σ).mp hs⟩
  · rintro ⟨b, τ⟩ ht
    have hτ := (Finset.mem_product.mp ht).2
    apply (mem_pin G x xs hn _).mpr
    rw [Function.update_idem, fix τ hτ]
    exact hτ
  · intro σ _
    exact (Function.update_idem _ _ _).trans (Function.update_eq_self _ _)
  · rintro ⟨b, τ⟩ ht
    have hτ := (Finset.mem_product.mp ht).2
    exact Prod.ext (Function.update_self _ _ _) ((Function.update_idem _ _ _).trans (fix τ hτ))

private lemma Z_pin (G : Formula M) (x : Lit M) :
    Z (G.pinFalse x) = 2 * falseCount G x := by
  simpa [Z, falseCount, prefixSet] using card_pin G x [] (by simp)

private lemma pin_free (G : Formula M) (x : Lit M) (hf : findOcc G x.1 = none) :
    G.pinFalse x = G := by
  have hn (C : List (Lit M)) (hC : C ∈ G.clauses) (y : Lit M) (hy : y ∈ C) :
      y.1 ≠ x.1 := by
    unfold findOcc at hf
    exact fun he => List.find?_eq_none.mp hf y
      (List.mem_flatten.mpr ⟨C, hC, hy⟩) (decide_eq_true he)
  have h₁ : (G.clauses.filter fun C => decide ((x.1, !x.2) ∉ C)) = G.clauses :=
    List.filter_eq_self.mpr fun C hC => decide_eq_true (fun hc => hn C hC _ hc rfl)
  have h₂ (C : List (Lit M)) (hC : C ∈ G.clauses) :
      (C.filter fun y => y ≠ x) = id C :=
    List.filter_eq_self.mpr fun y hy => decide_eq_true (fun e => hn C hC y hy (congrArg Prod.fst e))
  unfold Formula.pinFalse
  rw [h₁, List.map_congr_left h₂, List.map_id]

private lemma count_marginal (G : Formula M) (x : Lit M) :
    (Z G : ℚ) * pFalse G x = falseCount G x := by
  unfold pFalse
  by_cases hz : Z G = 0
  · have hle : falseCount G x ≤ Z G := by
      unfold falseCount Z
      rw [← Finset.filter_filter]
      exact Finset.card_filter_le _ _
    have hc := Nat.eq_zero_of_le_zero (hz ▸ hle)
    simp [hc]
  · exact mul_div_cancel₀ _ (by exact_mod_cast hz)

private lemma opposite_counts (G : Formula M) (x z : Lit M)
    (hv : z.1 = x.1) (hs : z.2 ≠ x.2) :
    falseCount G x + falseCount G z = Z G := by
  have hp (σ : Fin M → Bool) : (σ z.1 ≠ z.2) ↔ ¬ σ x.1 ≠ x.2 := by
    rw [hv, Bool.eq_not_of_ne hs]
    simp
  unfold falseCount Z
  simp_rw [hp]
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun σ : Fin M → Bool => G.eval σ = true)
    (fun σ => σ x.1 ≠ x.2)
  rw [Finset.filter_filter, Finset.filter_filter] at hc
  exact hc

private lemma step_count (G : Formula M) (x : Lit M) :
    (Z G : ℚ) * (stepFactor G x).prob = falseCount G x := by
  unfold stepFactor
  cases hf : findOcc G x.1 with
  | none =>
    have he := Z_pin G x
    rw [pin_free G x hf] at he
    rw [Factor.prob, he, Nat.cast_mul, Nat.cast_ofNat]
    ring
  | some z =>
    unfold findOcc at hf
    have hv : z.1 = x.1 := by simpa using List.find?_some hf
    dsimp only
    by_cases hs : z.2 = x.2
    · rw [if_pos hs, Factor.prob, Prod.ext hv hs, count_marginal]
    · rw [if_neg hs, Factor.prob, mul_sub, mul_one, count_marginal]
      exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast opposite_counts G x z hv hs)).symm

-- Keep the identity unnormalized through the induction, including empty solution sets.
private lemma prefix_count (G : Formula M) (xs : List (Lit M))
    (hn : (xs.map Prod.fst).Nodup) :
    ((prefixSet G xs).card : ℚ) = (Z G : ℚ) * ((prefixFactors G xs).map Factor.prob).prod := by
  induction xs generalizing G with
  | nil => simp [prefixSet, Z, prefixFactors]
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [factors_cons, List.map_cons, List.prod_cons, ← mul_assoc, step_count]
    have hc : ((prefixSet (G.pinFalse x) xs).card : ℚ) =
        2 * ((prefixSet G (x :: xs)).card : ℚ) := by exact_mod_cast card_pin G x xs hn.1
    have hz : (Z (G.pinFalse x) : ℚ) = 2 * (falseCount G x : ℚ) := by exact_mod_cast Z_pin G x
    apply mul_left_cancel₀ (show (2 : ℚ) ≠ 0 by decide)
    rw [← hc, ih _ hn.2, hz, mul_assoc]

theorem solution {M : ℕ} (H : Formula M) (h : Lit M) (hRT : ReadTwice H)
    (hN : Normalized H) (hD : IsDangling H h) (hP : IsPositive H h) (hocc : H.occ h.1 = 1) :
    (∀ f ∈ factorsOf H h, ∀ (lbl : Label) (G : Formula M) (z : Lit M),
        f = Factor.input lbl G z → IsDangling G z) ∧
      prefixQ H h = ((factorsOf H h).map Factor.prob).prod := by
  have hi : danglingIdx H h < H.clauses.length := by
    obtain ⟨C, hC, hh⟩ := hD.2 hocc
    exact List.findIdx_lt_length_of_exists ⟨C, hC, decide_eq_true hh⟩
  constructor
  · apply factors_dangling
    intro x hx
    unfold otherLits at hx
    rw [List.getD_eq_getElem _ _ hi] at hx
    exact occ_after_erase H hRT _ hi x (List.mem_of_mem_erase hx)
  · have hz : Z H ≤ Z (removeClause H h) := by
      unfold Z
      apply Finset.card_le_card
      intro σ hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Formula.eval,
        List.all_eq_true] at hs ⊢
      exact fun C hC => hs C (List.eraseIdx_subset hC)
    have hn : (Z (removeClause H h) : ℚ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le hP.1 hz).ne'
    change ((prefixSet (removeClause H h) (otherLits H h)).card : ℚ) / _ = _
    rw [prefix_count _ _ (other_nodup H h hN hi), mul_div_cancel_left₀ _ hn]
    rfl
