-- Prove2me | solution 1 for LubyRackoff.birthday_attack
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T21:04:21.729913+00:00
-- url     : https://prove2.me/submissions/6d8ebe58-c062-42e4-99ac-f64d5744b624

import Definitions.hex_f6.hex_f4.Def_LubyRackoff


namespace LubyRackoff

open Finset

section Prob
variable {Ω : Type*} [Fintype Ω]

lemma prob_def (P : Ω → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by
  classical
  rw [prob_def]; positivity

lemma prob_le_one (P : Ω → Prop) : prob P ≤ 1 := by
  classical
  rw [prob_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

lemma prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun ω _ hp => h ω hp))

lemma prob_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : prob P = prob Q := by
  have : P = Q := funext fun ω => propext (h ω)
  rw [this]

lemma prob_not [Nonempty Ω] (P : Ω → Prop) : prob (fun ω => ¬ P ω) = 1 - prob P := by
  classical
  rw [prob_def, prob_def, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]
  have := card_filter_add_card_filter_not (s := (univ : Finset Ω)) P
  rw [card_univ] at this
  rw [add_comm]; exact_mod_cast this

/-- Splitting an event along the values of a map into a finite set. -/
lemma prob_eq_sum {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β)
    (s : Finset β) (hs : ∀ ω, P ω → f ω ∈ s) :
    prob P = ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) := by
  classical
  rw [prob_def]
  simp_rw [prob_def, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := f) (t := s) (fun ω hω => hs ω (by simpa using hω))]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  congr 2; ext ω; simp

lemma sum_prob_le {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β) (s : Finset β) :
    ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) ≤ prob P := by
  classical
  rw [prob_eq_sum (fun ω => P ω) (fun ω => if f ω ∈ s then some (f ω) else none)
    (s.image some ∪ {none}) (by intro ω _; split_ifs with h <;> simp [h])]
  rw [sum_union (by simp), sum_image (by simp)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun b hb => le_of_eq ?_) (sum_nonneg fun _ _ => prob_nonneg _)
  apply prob_congr; intro ω
  constructor
  · rintro ⟨h1, rfl⟩; simp [h1, hb]
  · rintro ⟨h1, h2⟩; split_ifs at h2 with h <;> simp_all

end Prob

namespace OComp
variable {X Y α : Type}

/-- Running `c` against any oracle consistent with a transcript of `c` reproduces it. -/
lemma transcript_eq_iff (c : OComp X Y α) (O O' : X → Y) :
    c.transcript O = c.transcript O' ↔ ∀ p ∈ c.transcript O', O p.1 = p.2 := by
  induction c with
  | ret a => simp [transcript]
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2
      exact (ih _).1 h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1]; exact (ih _).2 h2

lemma eval_eq_of_transcript_eq (c : OComp X Y α) (O O' : X → Y)
    (h : c.transcript O = c.transcript O') : c.eval O = c.eval O' := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    simp only [eval]
    rw [h1] at h2 ⊢
    exact ih _ h2

end OComp

/-- The H-coefficient lemma. -/
theorem hcoeff_proof {X Y Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (D : Dist X Y) (O₁ : Ω₁ → X → Y) (O₂ : Ω₂ → X → Y) (good : List (X × Y) → Prop)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hgood : ∀ ω₂ : Ω₂, good (D.transcript (O₂ ω₂)) →
      (1 - ε₁) * prob (fun ω : Ω₂ => ∀ p ∈ D.transcript (O₂ ω₂), O₂ ω p.1 = p.2)
        ≤ prob (fun ω : Ω₁ => ∀ p ∈ D.transcript (O₂ ω₂), O₁ ω p.1 = p.2))
    (hbad : prob (fun ω : Ω₂ => ¬ good (D.transcript (O₂ ω))) ≤ ε₂) :
    adv D O₁ O₂ ≤ ε₁ + ε₂ := by
  classical
  -- one-sided bound for each output value
  have key : ∀ b : Bool, prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
      ≤ ε₁ + ε₂ := by
    intro b
    set S := (univ.filter (fun ω => D.eval (O₂ ω) = b)).image (fun ω => D.transcript (O₂ ω))
      with hS
    have hmem : ∀ τ ∈ S, ∃ ω₂, D.transcript (O₂ ω₂) = τ ∧ D.eval (O₂ ω₂) = b := by
      intro τ hτ; simp only [hS, mem_image, mem_filter, mem_univ, true_and] at hτ
      obtain ⟨ω, h1, h2⟩ := hτ; exact ⟨ω, h2, h1⟩
    have h2 : prob (fun ω => D.eval (O₂ ω) = b)
        = ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) :=
      prob_eq_sum _ (fun ω => D.transcript (O₂ ω)) S (fun ω h => by
        simp only [hS, mem_image, mem_filter, mem_univ, true_and]; exact ⟨ω, h, rfl⟩)
    have h1 : ∑ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ prob (fun ω => D.eval (O₁ ω) = b) := sum_prob_le _ _ _
    -- per-transcript probabilities
    have p2eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
        = prob (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    have p1eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        = prob (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    -- bad part
    have hbadS : ∑ τ ∈ S, (if good τ then 0 else
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) ≤ ε₂ := by
      refine le_trans ?_ hbad
      calc _ = ∑ τ ∈ S, prob (fun ω => (D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                ∧ D.transcript (O₂ ω) = τ) := by
              refine sum_congr rfl fun τ _ => ?_
              split_ifs with hg
              · symm
                have : ∀ ω, ¬ ((D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                    ∧ D.transcript (O₂ ω) = τ) := by
                  rintro ω ⟨⟨_, hn⟩, rfl⟩; exact hn hg
                rw [prob_def]; simp [this]
              · apply prob_congr; intro ω
                constructor
                · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hg⟩, rfl⟩
                · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        _ ≤ prob (fun ω => D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω))) := sum_prob_le _ _ _
        _ ≤ _ := prob_mono fun ω h => h.2
    have hgoodS : ∀ τ ∈ S,
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) := by
      intro τ hτ
      rw [p1eq τ hτ, p2eq τ hτ]
      have hp1 := prob_nonneg (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2)
      have hp2 := prob_nonneg (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2)
      split_ifs with hg
      · obtain ⟨ω₂, rfl, _⟩ := hmem τ hτ
        have := hgood ω₂ hg
        linarith
      · nlinarith
    have hsum2 : ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) ≤ 1 :=
      h2 ▸ prob_le_one _
    calc prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
        ≤ ∑ τ ∈ S, (prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)) := by
          rw [sum_sub_distrib, h2]; linarith
      _ ≤ ∑ τ ∈ S, (ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ))) :=
          sum_le_sum hgoodS
      _ ≤ ε₁ * 1 + ε₂ := by
          rw [sum_add_distrib, ← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left hsum2 hε₁) hbadS
      _ = ε₁ + ε₂ := by ring
  have ht := key true
  have hf := key false
  have e1 : prob (fun ω => D.eval (O₁ ω) = false) = 1 - prob (fun ω => D.eval (O₁ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  have e2 : prob (fun ω => D.eval (O₂ ω) = false) = 1 - prob (fun ω => D.eval (O₂ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  unfold adv
  rw [abs_le]
  constructor <;> linarith

end LubyRackoff


namespace LubyRackoff

open Finset

section
variable {Ω : Type*} [Fintype Ω]

lemma prob_eq_of_equiv (e : Ω ≃ Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q (e ω)) :
    prob P = prob Q := by
  classical
  rw [prob_def, prob_def]
  congr 2
  refine card_bij (fun ω _ => e ω) (by intro ω hω; simpa [h] using hω) (by intro a _ b _ hab; exact e.injective hab) ?_
  intro b hb
  refine ⟨e.symm b, by simpa [h] using hb, by simp⟩

/-- If an event splits evenly along the values of `g` in `S`, each piece has mass `prob P / |S|`. -/
lemma prob_split_even {β : Type*} [DecidableEq β] (P : Ω → Prop) (g : Ω → β) (S : Finset β)
    (hS : ∀ ω, P ω → g ω ∈ S)
    (hsym : ∀ y ∈ S, ∀ y' ∈ S, prob (fun ω => P ω ∧ g ω = y) = prob (fun ω => P ω ∧ g ω = y'))
    (y : β) (hy : y ∈ S) : prob (fun ω => P ω ∧ g ω = y) * S.card = prob P := by
  classical
  rw [prob_eq_sum P g S hS, sum_congr rfl (fun y' hy' => hsym y' hy' y hy), sum_const, nsmul_eq_mul,
    mul_comm]

lemma prob_exists_le {ι : Type*} (s : Finset ι) (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, prob (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob_def]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans ?_ (add_le_add (le_refl _) ih)
    rw [prob_def, prob_def, prob_def, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_insert, exists_eq_or_imp, mem_union] at hω ⊢
    exact hω

end

/-! ### Uniform functions -/

section Fun
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `f` agrees with the list of pairs `ρ`. -/
def Agrees {α β : Type} (f : α → β) (ρ : List (α × β)) : Prop := ∀ p ∈ ρ, f p.1 = p.2

lemma prob_fun_cons (ρ : List (A × B)) (x : A) (hx : x ∉ ρ.map Prod.fst) (y : B) :
    prob (fun f : A → B => Agrees f ((x, y) :: ρ)) * Fintype.card B
      = prob (fun f : A → B => Agrees f ρ) := by
  classical
  have h := prob_split_even (fun f : A → B => Agrees f ρ) (fun f => f x) univ (by simp)
    (by
      intro y₁ _ y₂ _
      apply prob_eq_of_equiv
        (Function.Involutive.toPerm (fun f : A → B => Function.update f x (Equiv.swap y₁ y₂ (f x)))
          (by intro f; ext z; by_cases hz : z = x <;> simp [hz, Function.update]))
      intro f
      change _ ↔ Agrees (Function.update f x (Equiv.swap y₁ y₂ (f x))) ρ ∧
        Function.update f x (Equiv.swap y₁ y₂ (f x)) x = y₂
      rw [Function.update_self]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, by simp [h2]⟩
        have hne : p.1 ≠ x := fun h => hx (List.mem_map.2 ⟨p, hp, h⟩)
        rw [Function.update_of_ne hne]; exact h1 p hp
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, ?_⟩
        · have hne : p.1 ≠ x := fun h => hx (List.mem_map.2 ⟨p, hp, h⟩)
          have := h1 p hp; rwa [Function.update_of_ne hne] at this
        · rw [Equiv.swap_apply_eq_iff] at h2; simpa using h2) y (mem_univ y)
  rw [card_univ] at h
  rw [← h]
  congr 1
  apply prob_congr; intro f
  simp [Agrees, and_comm]

lemma prob_fun_agrees [Nonempty B] (ρ : List (A × B)) (hρ : (ρ.map Prod.fst).Nodup) :
    prob (fun f : A → B => Agrees f ρ) = ((Fintype.card B : ℝ)⁻¹) ^ ρ.length := by
  classical
  induction ρ with
  | nil =>
    have : Fintype.card B ≠ 0 := Fintype.card_ne_zero
    simp [Agrees, prob_def, this]
  | cons p ρ ih =>
    simp only [List.map_cons, List.nodup_cons] at hρ
    have hB : (0 : ℝ) < Fintype.card B := by
      have : Nonempty B := ⟨p.2⟩
      exact_mod_cast Fintype.card_pos
    have := prob_fun_cons ρ p.1 hρ.1 p.2
    rw [ih hρ.2] at this
    rw [List.length_cons, pow_succ, ← this]
    field_simp

end Fun

/-! ### Uniform permutations -/

section Perm
variable {β : Type} [Fintype β] [DecidableEq β]

lemma prob_perm_cons (ρ : List (β × β)) (x : β) (hx : x ∉ ρ.map Prod.fst) (y : β)
    (hy : y ∉ ρ.map Prod.snd) :
    prob (fun π : Equiv.Perm β => Agrees π ((x, y) :: ρ))
        * (Fintype.card β - (ρ.map Prod.snd).toFinset.card : ℕ)
      = prob (fun π : Equiv.Perm β => Agrees π ρ) := by
  classical
  set S := univ \ (ρ.map Prod.snd).toFinset
  have hScard : S.card = Fintype.card β - (ρ.map Prod.snd).toFinset.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have h := prob_split_even (fun π : Equiv.Perm β => Agrees π ρ) (fun π => π x) S
    (by
      intro π hπ
      simp only [S, mem_sdiff, mem_univ, List.mem_toFinset, List.mem_map, true_and, not_exists,
        not_and]
      intro p hp hpx
      apply hx; refine List.mem_map.2 ⟨p, hp, ?_⟩
      apply π.injective; rw [hπ p hp, hpx])
    (by
      intro y₁ hy₁ y₂ hy₂
      simp only [S, mem_sdiff, mem_univ, List.mem_toFinset, true_and] at hy₁ hy₂
      apply prob_eq_of_equiv (Equiv.mulLeft (Equiv.swap y₁ y₂))
      intro π
      simp only [Agrees, Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
      have key : ∀ p ∈ ρ, p.2 ≠ y₁ ∧ p.2 ≠ y₂ := fun p hp =>
        ⟨fun h => hy₁ (List.mem_map.2 ⟨p, hp, h⟩), fun h => hy₂ (List.mem_map.2 ⟨p, hp, h⟩)⟩
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, by simp [h2]⟩
        rw [h1 p hp, Equiv.swap_apply_of_ne_of_ne (key p hp).1 (key p hp).2]
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, ?_⟩
        · have := h1 p hp
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (key p hp).1 (key p hp).2]
            at this
          exact this
        · rw [Equiv.swap_apply_eq_iff] at h2; simpa using h2) y
    (by simp [S, hy])
  rw [hScard] at h
  rw [← h]
  congr 1
  apply prob_congr; intro π
  simp [Agrees, and_comm]

/-- An injective list of pairs is matched by a uniform permutation with probability
`∏_{i<m} 1/(|β| - i)`. -/
lemma prob_perm_agrees (ρ : List (β × β)) (h1 : (ρ.map Prod.fst).Nodup)
    (h2 : (ρ.map Prod.snd).Nodup) :
    prob (fun π : Equiv.Perm β => Agrees π ρ)
      = ∏ i ∈ range ρ.length, ((Fintype.card β : ℝ) - i)⁻¹ := by
  classical
  induction ρ with
  | nil => simp [Agrees, prob_def]
  | cons p ρ ih =>
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    have := prob_perm_cons ρ p.1 h1.1 p.2 h2.1
    rw [ih h1.2 h2.2, List.toFinset_card_of_nodup h2.2, List.length_map] at this
    have hlt : ρ.length < Fintype.card β := by
      have := (p.2 :: ρ.map Prod.snd).toFinset.card_le_univ
      rw [List.toFinset_card_of_nodup (List.nodup_cons.2 h2)] at this
      simpa using this
    rw [List.length_cons, prod_range_succ]
    have hpos : (0 : ℝ) < ((Fintype.card β - ρ.length : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hlt
    rw [← this, Nat.cast_sub hlt.le] at *
    field_simp

end Perm

end LubyRackoff


namespace LubyRackoff

open Finset

namespace OComp
variable {X Y α : Type}

/-- Run with oracle `O` after history `h`, `c` makes a query whose answer is bad. -/
def BadIn (bad : List (X × Y) → X → Y → Prop) (O : X → Y) : List (X × Y) → OComp X Y α → Prop
  | _, ret _ => False
  | h, query x k => bad h x (O x) ∨ BadIn bad O (h ++ [(x, O x)]) (k (O x))

end OComp

section
variable {Ω : Type*} [Fintype Ω]

/-- Indicator of an event, as a real. -/
noncomputable def ind (P : Ω → Prop) (ω : Ω) : ℝ := by
  classical exact if P ω then 1 else 0

lemma ind_nonneg (P : Ω → Prop) (ω : Ω) : 0 ≤ ind P ω := by
  unfold ind; split_ifs <;> norm_num

lemma prob_eq_sum_ind (P : Ω → Prop) : prob P = (∑ ω, ind P ω) / Fintype.card Ω := by
  classical
  rw [prob_def]; congr 1
  simp [ind, sum_boole]

lemma ind_le_of_imp {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) (ω : Ω) : ind P ω ≤ ind Q ω := by
  unfold ind; by_cases hp : P ω
  · simp [hp, h ω hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

lemma ind_or_le (P Q : Ω → Prop) (ω : Ω) :
    ind (fun ω => P ω ∨ Q ω) ω ≤ ind P ω + ind Q ω := by
  unfold ind; by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq]

lemma prob_le_of_sum_ind {P : Ω → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ ω, ind P ω ≤ c * Fintype.card Ω) : prob P ≤ c := by
  rw [prob_eq_sum_ind]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp only [h0, Nat.cast_zero, div_zero]; exact hc
  · rw [div_le_iff₀ (by exact_mod_cast h0)]; exact h

end

/-- Sum of `δ j` over `j ∈ [a, a + l)`. -/
noncomputable def segSum (δ : ℕ → ℝ) (a l : ℕ) : ℝ := ∑ j ∈ Ico a (a + l), δ j

lemma segSum_succ (δ : ℕ → ℝ) (a l : ℕ) : segSum δ a (l + 1) = δ a + segSum δ (a + 1) l := by
  unfold segSum
  rw [show a + (l + 1) = (a + 1) + l by omega, sum_eq_sum_Ico_succ_bot (by omega)]

lemma segSum_mono (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j) (a : ℕ) {l l' : ℕ} (h : l ≤ l') :
    segSum δ a l ≤ segSum δ a l' :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega)) (fun j _ _ => hδ j)

/-- Adaptive union bound: if, after any history `h`, the next answer is bad with
probability at most `δ |h|` (relative to the history), the run hits a bad answer with
probability at most the sum of `δ j` over the queries made. -/
lemma sum_ind_badIn {X Y Ω : Type} [Fintype Y] [Fintype Ω] (O : Ω → X → Y)
    (bad : List (X × Y) → X → Y → Prop) (δ : ℕ → ℝ)
    (hδ : ∀ (h : List (X × Y)) (x : X),
      ∑ ω, ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
        ≤ δ h.length * ∑ ω, ind (fun ω => Agrees (O ω) h) ω) :
    ∀ (c : OComp X Y Bool) (h : List (X × Y)),
      ∑ ω, ind (fun ω => Agrees (O ω) h ∧ OComp.BadIn bad (O ω) h c) ω
        ≤ ∑ ω, ind (fun ω => Agrees (O ω) h) ω
            * segSum δ h.length ((c.transcript (O ω)).length) := by
  classical
  intro c
  induction c with
  | ret a =>
    intro h
    simp [OComp.BadIn, OComp.transcript, segSum, ind]
  | query x k ih =>
    intro h
    have split1 : ∀ ω, ind (fun ω => Agrees (O ω) h ∧ OComp.BadIn bad (O ω) h (OComp.query x k)) ω
        ≤ ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
          + ind (fun ω => Agrees (O ω) (h ++ [(x, O ω x)]) ∧
              OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x))) ω := by
      intro ω
      refine le_trans (ind_le_of_imp (Q := fun ω => (Agrees (O ω) h ∧ bad h x (O ω x)) ∨
        (Agrees (O ω) (h ++ [(x, O ω x)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x)))) ?_ ω) (ind_or_le _ _ ω)
      intro ω ⟨hA, hB⟩
      simp only [OComp.BadIn] at hB
      rcases hB with hB | hB
      · exact Or.inl ⟨hA, hB⟩
      · refine Or.inr ⟨?_, hB⟩
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hA p hp
        · rfl
    -- regroup the second sum by the answer `a = O ω x`
    have regroup : ∀ F : Y → Ω → ℝ,
        ∑ ω, F (O ω x) ω = ∑ a, ∑ ω, (if O ω x = a then F a ω else 0) := by
      intro F
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_ite_eq]; simp
    have hA_iff : ∀ (a : Y) (ω : Ω), (O ω x = a ∧ Agrees (O ω) h) ↔
        Agrees (O ω) (h ++ [(x, a)]) := by
      intro a ω
      simp only [Agrees, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨rfl, hA⟩ p (hp | rfl)
        · exact hA p hp
        · rfl
      · intro hA
        exact ⟨hA (x, a) (Or.inr rfl), fun p hp => hA p (Or.inl hp)⟩
    have step2 : ∑ ω, ind (fun ω => Agrees (O ω) (h ++ [(x, O ω x)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x))) ω
        ≤ ∑ ω, ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k (O ω x)).transcript (O ω)).length) := by
      have r1 := regroup (fun a ω => ind (fun ω => Agrees (O ω) (h ++ [(x, a)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, a)]) (k a)) ω)
      have r2 := regroup (fun a ω => ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k a).transcript (O ω)).length))
      refine le_of_eq_of_le r1 (le_of_le_of_eq ?_ r2.symm)
      refine sum_le_sum fun a _ => ?_
      have e1 : ∀ ω, (if O ω x = a then ind (fun ω => Agrees (O ω) (h ++ [(x, a)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, a)]) (k a)) ω else 0)
          = ind (fun ω => Agrees (O ω) (h ++ [(x, a)]) ∧
              OComp.BadIn bad (O ω) (h ++ [(x, a)]) (k a)) ω := by
        intro ω
        split_ifs with hx
        · rfl
        · unfold ind
          rw [if_neg]
          rintro ⟨hA, _⟩
          exact hx ((hA_iff a ω).2 hA).1
      have e2 : ∀ ω, (if O ω x = a then ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k a).transcript (O ω)).length) else 0)
          = ind (fun ω => Agrees (O ω) (h ++ [(x, a)])) ω
            * segSum δ (h.length + 1) (((k a).transcript (O ω)).length) := by
        intro ω
        unfold ind
        by_cases hx : O ω x = a
        · by_cases hA : Agrees (O ω) h
          · have := (hA_iff a ω).1 ⟨hx, hA⟩
            simp [hx, hA, this]
          · have : ¬ Agrees (O ω) (h ++ [(x, a)]) := fun h' => hA ((hA_iff a ω).2 h').2
            simp [hx, hA, this]
        · have : ¬ Agrees (O ω) (h ++ [(x, a)]) := fun h' => hx ((hA_iff a ω).2 h').1
          simp [hx, this]
      simp_rw [e1, e2]
      have := ih a (h ++ [(x, a)])
      simpa using this
    calc _ ≤ ∑ ω, (ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
          + ind (fun ω => Agrees (O ω) (h ++ [(x, O ω x)]) ∧
              OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x))) ω) := sum_le_sum fun ω _ => split1 ω
      _ ≤ δ h.length * ∑ ω, ind (fun ω => Agrees (O ω) h) ω
          + ∑ ω, ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k (O ω x)).transcript (O ω)).length) := by
          rw [sum_add_distrib]; exact add_le_add (hδ h x) step2
      _ = _ := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ω _ => ?_
          simp only [OComp.transcript, List.length_cons, segSum_succ]
          ring

/-- Probability form of the adaptive union bound for a query-bounded algorithm. -/
lemma prob_badIn_le {X Y Ω : Type} [Fintype Y] [Fintype Ω] (O : Ω → X → Y)
    (bad : List (X × Y) → X → Y → Prop) (δ : ℕ → ℝ) (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : ∀ (h : List (X × Y)) (x : X),
      ∑ ω, ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
        ≤ δ h.length * ∑ ω, ind (fun ω => Agrees (O ω) h) ω)
    (c : OComp X Y Bool) (q : ℕ) (hq : c.QueryBounded q) :
    prob (fun ω => OComp.BadIn bad (O ω) [] c) ≤ ∑ j ∈ range q, δ j := by
  have := sum_ind_badIn O bad δ hδ c []
  apply prob_le_of_sum_ind (sum_nonneg fun j _ => hδ0 j)
  have hS : ∀ ω, segSum δ 0 ((c.transcript (O ω)).length) ≤ ∑ j ∈ range q, δ j := by
    intro ω
    have := segSum_mono δ hδ0 0 (hq (O ω))
    simpa [segSum] using this
  calc ∑ ω, ind (fun ω => OComp.BadIn bad (O ω) [] c) ω
      = ∑ ω, ind (fun ω => Agrees (O ω) [] ∧ OComp.BadIn bad (O ω) [] c) ω := by
        refine sum_congr rfl fun ω _ => ?_
        unfold ind; congr 1; apply propext; simp [Agrees]
    _ ≤ ∑ ω, ind (fun ω => Agrees (O ω) []) ω * segSum δ 0 ((c.transcript (O ω)).length) := this
    _ ≤ ∑ ω, (∑ j ∈ range q, δ j) := by
        refine sum_le_sum fun ω _ => ?_
        have h1 : ind (fun ω => Agrees (O ω) []) ω = 1 := by simp [ind, Agrees]
        rw [h1, one_mul]; exact hS ω
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end LubyRackoff


namespace LubyRackoff

open Finset

section Transfer
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

lemma prob_transfer (e : Ω ≃ Ω') (P : Ω → Prop) : prob P = prob (fun ω' => P (e.symm ω')) := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e]
  congr 2
  refine card_bij (fun ω _ => e ω) (by intro ω hω; simpa using hω)
    (by intro a _ b _ h; exact e.injective h) ?_
  intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

lemma sum_ind_prod {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) (Q : A → B → Prop) :
    ∑ x : A × B, ind (fun x => P x.1 ∧ Q x.1 x.2) x
      = ∑ a, ind P a * ∑ b, ind (Q a) b := by
  classical
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold ind; by_cases hp : P a <;> by_cases hq : Q a b <;> simp [hp, hq]

lemma prob_prod_indep {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    prob (fun x : A × B => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  rw [prob_eq_sum_ind, prob_eq_sum_ind, prob_eq_sum_ind,
    sum_ind_prod P (fun _ => Q), Fintype.card_prod, ← sum_mul]
  push_cast
  rw [div_mul_div_comm]

end Transfer

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

lemma N_pos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos

/-- Two distinct points of a uniform function differ by a given amount with probability `1/N`. -/
lemma prob_fun_shift (a b c : G) (hab : a ≠ b) :
    prob (fun f : G → G => f a = f b + c) = N⁻¹ := by
  classical
  rw [prob_eq_sum (fun f : G → G => f a = f b + c) (fun f => f b) univ (by simp)]
  have : ∀ y : G, prob (fun f : G → G => f a = f b + c ∧ f b = y)
      = prob (fun f : G → G => Agrees f [(a, y + c), (b, y)]) := by
    intro y; apply prob_congr; intro f
    simp only [Agrees, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2], h2⟩
  simp_rw [this]
  rw [sum_congr rfl fun y _ => prob_fun_agrees [(a, y + c), (b, y)] (by simp [hab])]
  simp only [List.length_cons, List.length_nil]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have := N_pos (G := G)
  rw [show (0 + 1 + 1 : ℕ) = 2 by rfl]
  field_simp

/-- Collisions of `p ↦ p.1 + f p.2` over distinct points. -/
lemma prob_collide (l : List (G × G)) (hl : l.Nodup) :
    prob (fun f : G → G => ¬ (l.map (fun p => p.1 + f p.2)).Nodup)
      ≤ (l.length : ℝ) * (l.length - 1) / (2 * N) := by
  classical
  induction l with
  | nil => simp [prob_def]
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    have hN := N_pos (G := G)
    calc prob (fun f : G → G => ¬ ((p :: l).map (fun p => p.1 + f p.2)).Nodup)
        ≤ prob (fun f : G → G => (∃ r ∈ l.toFinset, p.1 + f p.2 = r.1 + f r.2)
            ∨ ¬ (l.map (fun p => p.1 + f p.2)).Nodup) := by
          apply prob_mono; intro f hf
          simp only [List.map_cons, List.nodup_cons, not_and_or, not_not, List.mem_map] at hf
          rcases hf with ⟨r, hr, he⟩ | hf
          · exact Or.inl ⟨r, List.mem_toFinset.2 hr, he.symm⟩
          · exact Or.inr hf
      _ ≤ prob (fun f : G → G => ∃ r ∈ l.toFinset, p.1 + f p.2 = r.1 + f r.2)
          + prob (fun f : G → G => ¬ (l.map (fun p => p.1 + f p.2)).Nodup) := by
          have := prob_exists_le ({true, false} : Finset Bool)
            (fun b (f : G → G) => if b then (∃ r ∈ l.toFinset, p.1 + f p.2 = r.1 + f r.2)
              else ¬ (l.map (fun p => p.1 + f p.2)).Nodup)
          simp only [mem_insert, mem_singleton, Bool.true_eq_false, not_false_eq_true,
            sum_insert, sum_singleton, if_true, Bool.false_eq_true, if_false] at this
          refine le_trans (prob_mono ?_) this
          intro f hf
          rcases hf with hf | hf
          · exact ⟨true, by simp, by simpa using hf⟩
          · exact ⟨false, by simp, by simpa using hf⟩
      _ ≤ (l.length : ℝ) * N⁻¹ + (l.length : ℝ) * (l.length - 1) / (2 * N) := by
          refine add_le_add ?_ (ih hl.2)
          refine le_trans (prob_exists_le _ _) ?_
          rw [← List.toFinset_card_of_nodup hl.2]
          rw [← nsmul_eq_mul]
          rw [← sum_const]
          refine sum_le_sum fun r hr => ?_
          have hr' : r ∈ l := List.mem_toFinset.1 hr
          have hne : p ≠ r := fun h => hl.1 (h ▸ hr')
          by_cases hR : p.2 = r.2
          · have hL : p.1 ≠ r.1 := fun h => hne (Prod.ext h hR)
            have : prob (fun f : G → G => p.1 + f p.2 = r.1 + f r.2) = 0 := by
              rw [prob_def]
              have : univ.filter (fun f : G → G => p.1 + f p.2 = r.1 + f r.2) = ∅ := by
                ext f; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
                rw [hR]; intro h; exact hL (add_right_cancel h)
              simp [this]
            rw [this]; positivity
          · rw [show (fun f : G → G => p.1 + f p.2 = r.1 + f r.2)
                = (fun f : G → G => f p.2 = f r.2 + (r.1 - p.1)) by
                funext f; apply propext; constructor
                · intro h
                  calc f p.2 = (p.1 + f p.2) - p.1 := by abel
                    _ = (r.1 + f r.2) - p.1 := by rw [h]
                    _ = f r.2 + (r.1 - p.1) := by abel
                · intro h
                  rw [h]; abel]
            rw [prob_fun_shift _ _ _ hR]
      _ = ((p :: l).length : ℝ) * ((p :: l).length - 1) / (2 * N) := by
          simp only [List.length_cons]; push_cast; field_simp; ring

end LubyRackoff

namespace LubyRackoff

open Finset

section Cond
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

lemma sum_ind_eq_prob_mul (P : B → Prop) : ∑ b, ind P b = prob P * Fintype.card B := by
  rw [prob_eq_sum_ind]
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h0 | h0
  · have : IsEmpty B := Fintype.card_eq_zero_iff.1 h0
    simp
  · field_simp

lemma prob_cond [Nonempty B] (P : A → Prop) (Q : A → B → Prop) (u : ℝ) (hu : ∀ a, P a → prob (Q a) = u) :
    prob (fun x : A × B => P x.1 ∧ Q x.1 x.2) = prob P * u := by
  classical
  rw [prob_eq_sum_ind, sum_ind_prod, prob_eq_sum_ind, Fintype.card_prod]
  have : ∀ a, ind P a * ∑ b, ind (Q a) b = ind P a * (u * Fintype.card B) := by
    intro a
    unfold ind; by_cases hp : P a
    · simp only [hp, if_true, one_mul]
      rw [← hu a hp, ← sum_ind_eq_prob_mul]; rfl
    · simp [hp]
  simp_rw [this]
  rw [← sum_mul]
  have h0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
end Cond

end LubyRackoff


namespace LubyRackoff

open Finset

/-- Weierstrass product inequality. -/
lemma prod_one_sub_ge (t : ℕ → ℝ) (m : ℕ) (h0 : ∀ i < m, 0 ≤ t i) (h1 : ∀ i < m, t i ≤ 1) :
    1 - ∑ i ∈ range m, t i ≤ ∏ i ∈ range m, (1 - t i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have ih' := ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
    have hS : 0 ≤ ∑ i ∈ range m, t i := sum_nonneg fun i hi => h0 i (by simp at hi; omega)
    have ht0 := h0 m (by omega)
    have ht1 := h1 m (by omega)
    nlinarith

/-- `(1 - m(m-1)/(2M)) ∏_{i<m} (M-i)⁻¹ ≤ M^{-m}` for `m ≤ M`. -/
lemma ideal_ratio (M m : ℕ) (hm : m ≤ M) :
    (1 - (m : ℝ) * (m - 1) / (2 * M)) * ∏ i ∈ range m, ((M : ℝ) - i)⁻¹ ≤ ((M : ℝ)⁻¹) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hsum : ∑ i ∈ range m, ((i : ℝ) / M) = (m : ℝ) * (m - 1) / (2 * M) := by
    rw [← sum_div]
    have := sum_range_id_mul_two m
    have h2 : (∑ i ∈ range m, (i : ℝ)) = (m : ℝ) * (m - 1) / 2 := by
      have : ((∑ i ∈ range m, i : ℕ) : ℝ) * 2 = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    rw [h2]; field_simp
  have hprod := prod_one_sub_ge (fun i => (i : ℝ) / M) m (fun i _ => by positivity)
    (fun i hi => by rw [div_le_one hM]; exact_mod_cast (by omega : i ≤ M))
  rw [hsum] at hprod
  have hnn : 0 ≤ ∏ i ∈ range m, ((M : ℝ) - i)⁻¹ := prod_nonneg fun i hi => by
    simp at hi; have : (i : ℝ) < M := by exact_mod_cast (by omega : i < M)
    exact inv_nonneg.2 (by linarith)
  calc _ ≤ (∏ i ∈ range m, (1 - (i : ℝ) / M)) * ∏ i ∈ range m, ((M : ℝ) - i)⁻¹ :=
        mul_le_mul_of_nonneg_right hprod hnn
    _ = ∏ i ∈ range m, ((1 - (i : ℝ) / M) * ((M : ℝ) - i)⁻¹) := by rw [prod_mul_distrib]
    _ = ∏ i ∈ range m, (M : ℝ)⁻¹ := by
        refine prod_congr rfl fun i hi => ?_
        simp at hi; have : (i : ℝ) < M := by exact_mod_cast (by omega : i < M)
        have : (M : ℝ) - i ≠ 0 := by linarith
        field_simp
    _ = _ := by simp

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

/-- The equivalence `(Fin 3 → α) ≃ α × (α × α)`. -/
def fin3Equiv (α : Type) : (Fin 3 → α) ≃ α × (α × α) where
  toFun f := (f 0, (f 1, f 2))
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv x := rfl

@[simp] lemma fin3Equiv_symm_0 {α : Type} (x : α × (α × α)) : (fin3Equiv α).symm x 0 = x.1 := rfl
@[simp] lemma fin3Equiv_symm_1 {α : Type} (x : α × (α × α)) : (fin3Equiv α).symm x 1 = x.2.1 := rfl
@[simp] lemma fin3Equiv_symm_2 {α : Type} (x : α × (α × α)) : (fin3Equiv α).symm x 2 = x.2.2 := rfl

lemma feistel3_apply (f : Fin 3 → G → G) (x : G × G) :
    feistel f x = (x.2 + f 1 (x.1 + f 0 x.2),
      (x.1 + f 0 x.2) + f 2 (x.2 + f 1 (x.1 + f 0 x.2))) := by
  simp [feistel, List.ofFn_succ, Equiv.trans_apply, round]

/-- Real world of three rounds: a list of input/output pairs with distinct inputs and
distinct left outputs is matched with probability at least `(1 - m(m-1)/(2N)) N^{-2m}`. -/
lemma real3 (ρ : List ((G × G) × (G × G))) (h1 : (ρ.map Prod.fst).Nodup)
    (h2 : (ρ.map (fun p => p.2.1)).Nodup) :
    (1 - (ρ.length : ℝ) * (ρ.length - 1) / (2 * N)) * (N⁻¹) ^ (2 * ρ.length)
      ≤ prob (fun f : Fin 3 → G → G => Agrees (feistel f) ρ) := by
  classical
  set X : (G → G) → (G × G) × (G × G) → G := fun f0 p => p.1.1 + f0 p.1.2
  set Good : (G → G) → Prop := fun f0 => (ρ.map (fun p => X f0 p)).Nodup
  set ρ1 : (G → G) → List (G × G) := fun f0 => ρ.map (fun p => (X f0 p, p.2.1 - p.1.2))
  set ρ2 : (G → G) → List (G × G) := fun f0 => ρ.map (fun p => (p.2.1, p.2.2 - X f0 p))
  rw [prob_transfer (fin3Equiv (G → G))]
  have hev : ∀ x : (G → G) × ((G → G) × (G → G)),
      (Good x.1 ∧ (Agrees x.2.1 (ρ1 x.1) ∧ Agrees x.2.2 (ρ2 x.1))) →
        Agrees (feistel ((fin3Equiv (G → G)).symm x)) ρ := by
    rintro ⟨f0, f1, f2⟩ ⟨_, hA1, hA2⟩ p hp
    have e1 := hA1 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    have e2 := hA2 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    simp only [X] at e1 e2
    rw [feistel3_apply]
    simp only [fin3Equiv_symm_0, fin3Equiv_symm_1, fin3Equiv_symm_2]
    rw [e1]
    have hS : p.1.2 + (p.2.1 - p.1.2) = p.2.1 := by abel
    rw [hS, e2]
    ext <;> simp
  refine le_trans ?_ (prob_mono hev)
  have hc := prob_cond Good (fun a (y : (G → G) × (G → G)) => Agrees y.1 (ρ1 a) ∧ Agrees y.2 (ρ2 a))
      ((N⁻¹) ^ ρ.length * (N⁻¹) ^ ρ.length) (by
    intro f0 hg
    rw [prob_prod_indep (fun y => Agrees y (ρ1 f0)) (fun y => Agrees y (ρ2 f0))]
    rw [prob_fun_agrees (ρ1 f0) (by simpa [ρ1, List.map_map, Function.comp_def] using hg),
      prob_fun_agrees (ρ2 f0) (by simpa [ρ2, List.map_map, Function.comp_def] using h2)]
    simp [ρ1, ρ2])
  refine le_of_le_of_eq ?_ hc.symm
  have hgood : 1 - (ρ.length : ℝ) * (ρ.length - 1) / (2 * N) ≤ prob Good := by
    have := prob_collide (G := G) (ρ.map Prod.fst) (List.Nodup.of_map id (by simpa using h1))
    rw [List.length_map] at this
    have e : prob (fun f0 : G → G => ¬ Good f0) = 1 - prob Good := prob_not _
    have : prob (fun f0 : G → G => ¬ Good f0) ≤ (ρ.length : ℝ) * (ρ.length - 1) / (2 * N) := by
      refine le_trans (le_of_eq ?_) this
      apply prob_congr; intro f0; simp [Good, X, List.map_map, Function.comp_def]
    linarith
  rw [← pow_add, ← two_mul]
  exact mul_le_mul_of_nonneg_right hgood (by positivity)

end LubyRackoff


namespace LubyRackoff

open Finset

namespace OComp
variable {X Y α : Type}

lemma transcript_agrees (c : OComp X Y α) (O : X → Y) : Agrees O (c.transcript O) :=
  (transcript_eq_iff c O O).1 rfl

lemma length_transcript_le (c : OComp X Y α) (q : ℕ) (hq : c.QueryBounded q) (O : X → Y) :
    (c.transcript O).length ≤ q := hq O

end OComp

section Coll
variable {X Y : Type} [DecidableEq X]

/-- Two different entries of `l` whose answers are related by `r`. -/
def Coll (r : Y → Y → Prop) (l : List (X × Y)) : Prop :=
  ∃ p ∈ l, ∃ p' ∈ l, p ≠ p' ∧ r p.2 p'.2

/-- A fresh query whose answer is related by `r` to an earlier answer. -/
def freshBad (r : Y → Y → Prop) (h : List (X × Y)) (x : X) (y : Y) : Prop :=
  x ∉ h.map Prod.fst ∧ ∃ p ∈ h, r p.2 y

lemma coll_badIn (r : Y → Y → Prop) (hr : ∀ a b, r a b → r b a) (O : X → Y) :
    ∀ (c : OComp X Y Bool) (h : List (X × Y)), Agrees O h →
      Coll r (h ++ c.transcript O) → Coll r h ∨ OComp.BadIn (freshBad r) O h c := by
  intro c
  induction c with
  | ret a => intro h _ hc; left; simpa [OComp.transcript] using hc
  | query x k ih =>
    intro h hA hc
    have hA' : Agrees O (h ++ [(x, O x)]) := by
      intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hA p hp
      · rfl
    have hc' : Coll r ((h ++ [(x, O x)]) ++ (k (O x)).transcript O) := by
      simpa [OComp.transcript] using hc
    rcases ih (O x) _ hA' hc' with hcol | hbad
    · obtain ⟨p, hp, p', hp', hne, hrel⟩ := hcol
      simp only [List.mem_append, List.mem_singleton] at hp hp'
      by_cases hx : x ∈ h.map Prod.fst
      · -- the new entry already occurs in `h`
        obtain ⟨p0, hp0, hp0x⟩ := List.mem_map.1 hx
        have he : (x, O x) ∈ h := by
          have := hA p0 hp0; rw [hp0x] at this
          have e : p0 = (x, O x) := Prod.ext hp0x this.symm
          rw [← e]; exact hp0
        left
        refine ⟨p, ?_, p', ?_, hne, hrel⟩
        · rcases hp with hp | rfl; exact hp; exact he
        · rcases hp' with hp' | rfl; exact hp'; exact he
      · rcases hp with hp | rfl <;> rcases hp' with hp' | rfl
        · exact Or.inl ⟨p, hp, p', hp', hne, hrel⟩
        · exact Or.inr (Or.inl ⟨hx, p, hp, hrel⟩)
        · exact Or.inr (Or.inl ⟨hx, p', hp', hr _ _ hrel⟩)
        · exact absurd rfl hne
    · exact Or.inr (Or.inr hbad)

end Coll

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

lemma card_GG : (Fintype.card (G × G) : ℝ) = N ^ 2 := by
  rw [Fintype.card_prod]; push_cast; ring

/-- Facts about the deduplicated transcript of a permutation. -/
lemma dedup_facts {β : Type} [DecidableEq β] (π0 : Equiv.Perm β) (h : List (β × β))
    (hA : Agrees π0 h) :
    (∀ P : β → β, Agrees P h ↔ Agrees P h.dedup) ∧ (h.dedup.map Prod.fst).Nodup ∧
      (h.dedup.map Prod.snd).Nodup ∧ h.dedup.length ≤ h.length ∧ Agrees π0 h.dedup := by
  have hmem : ∀ p, p ∈ h.dedup ↔ p ∈ h := fun p => List.mem_dedup
  have hA' : Agrees π0 h.dedup := fun p hp => hA p ((hmem p).1 hp)
  refine ⟨fun P => ⟨fun hP p hp => hP p ((hmem p).1 hp), fun hP p hp => hP p ((hmem p).2 hp)⟩,
    ?_, ?_, (List.dedup_sublist h).length_le, hA'⟩
  · refine List.Nodup.map_on ?_ (List.nodup_dedup h)
    intro a ha b hb hab
    exact Prod.ext hab (by rw [← hA' a ha, ← hA' b hb, hab])
  · refine List.Nodup.map_on ?_ (List.nodup_dedup h)
    intro a ha b hb hab
    have : π0 a.1 = π0 b.1 := by rw [hA' a ha, hA' b hb, hab]
    exact Prod.ext (π0.injective this) hab

-- One fresh query of a uniform permutation lands in the left column of an earlier answer
-- with probability at most `|h| / N`, relative to the history `h`.
set_option maxHeartbeats 400000 in
lemma step_left (h : List ((G × G) × (G × G))) (x : G × G) :
    prob (fun π : Equiv.Perm (G × G) => Agrees (fwd π) h ∧
        freshBad (fun y y' : G × G => y.1 = y'.1) h x (fwd π x))
      ≤ (h.length / N) * prob (fun π : Equiv.Perm (G × G) => Agrees (fwd π) h) := by
  classical
  have hN : (0 : ℝ) < N := N_pos
  by_cases hx : x ∈ h.map Prod.fst
  · have : prob (fun π : Equiv.Perm (G × G) => Agrees (fwd π) h ∧
        freshBad (fun y y' : G × G => y.1 = y'.1) h x (fwd π x)) = 0 := by
      rw [prob_def]; simp [freshBad, hx]
    rw [this]; exact mul_nonneg (by positivity) (prob_nonneg _)
  by_cases hA : ∃ π0 : Equiv.Perm (G × G), Agrees π0 h
  swap
  · push Not at hA
    have : prob (fun π : Equiv.Perm (G × G) => Agrees (fwd π) h ∧
        freshBad (fun y y' : G × G => y.1 = y'.1) h x (fwd π x)) = 0 := by
      rw [prob_def]; simp only [fwd]; simp [hA]
    rw [this]; exact mul_nonneg (by positivity) (prob_nonneg _)
  obtain ⟨π0, hπ0⟩ := hA
  obtain ⟨hiff, hfst, hsnd, hlen, -⟩ := dedup_facts π0 h hπ0
  set ρ := h.dedup with hρ
  set m := ρ.length with hm
  have hxρ : x ∉ ρ.map Prod.fst := by
    intro hx'; apply hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx'
    exact List.mem_map.2 ⟨p, List.mem_dedup.1 hp, rfl⟩
  set P := prob (fun π : Equiv.Perm (G × G) => Agrees π ρ) with hP
  have hPeq : prob (fun π : Equiv.Perm (G × G) => Agrees (fwd π) h) = P :=
    prob_congr fun π => hiff π
  rw [hPeq]
  by_cases hmN : N < m
  · calc _ ≤ P := by
            rw [← hPeq]; exact prob_mono fun π hπ => hπ.1
      _ ≤ (h.length / N) * P := by
            have : (1 : ℝ) ≤ h.length / N := by
              rw [le_div_iff₀ hN]
              have : (m : ℝ) ≤ h.length := by exact_mod_cast hlen
              linarith
            have hPn : 0 ≤ P := prob_nonneg _
            nlinarith
  push Not at hmN
  -- the set of bad answers
  set Bf : Finset (G × G) := univ.filter (fun y => ∃ p ∈ ρ, p.2.1 = y.1) with hBf
  set secs := (ρ.map Prod.snd).toFinset with hsecs
  have hsecs_card : secs.card = m := by
    rw [hsecs, List.toFinset_card_of_nodup hsnd, List.length_map]
  have hsub : secs ⊆ Bf := by
    intro y hy
    simp only [hsecs, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    simp only [hBf, mem_filter, mem_univ, true_and]; exact ⟨p, hp, rfl⟩
  have hBf_card : Bf.card ≤ m * Fintype.card G := by
    have : Bf ⊆ (ρ.map (fun p => p.2.1)).toFinset ×ˢ univ := by
      intro y hy
      simp only [hBf, mem_filter, mem_univ, true_and] at hy
      obtain ⟨p, hp, he⟩ := hy
      simp only [mem_product, List.mem_toFinset, List.mem_map, mem_univ, and_true]
      exact ⟨p, hp, he⟩
    refine (card_le_card this).trans ?_
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (by simp [hm]))
  -- room left for the fresh answer
  have hroom : m < Fintype.card (G × G) := by
    have h1 := (x :: ρ.map Prod.fst).toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup (List.nodup_cons.2 ⟨hxρ, hfst⟩)] at h1
    simpa [hm] using h1
  -- each fresh value has the same mass
  have ht : ∀ y ∉ ρ.map Prod.snd,
      prob (fun π : Equiv.Perm (G × G) => Agrees π ρ ∧ π x = y)
        = P / ((Fintype.card (G × G) - m : ℕ) : ℝ) := by
    intro y hy
    have := prob_perm_cons ρ x hxρ y hy
    rw [← hsecs, hsecs_card] at this
    have hpos : (0 : ℝ) < ((Fintype.card (G × G) - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hroom
    rw [eq_div_iff hpos.ne']
    calc _ = prob (fun π : Equiv.Perm (G × G) => Agrees π ((x, y) :: ρ))
          * ((Fintype.card (G × G) - m : ℕ) : ℝ) := by
          congr 1; apply prob_congr; intro π; simp [Agrees, and_comm]
      _ = P := this
  have h0 : ∀ y ∈ ρ.map Prod.snd,
      prob (fun π : Equiv.Perm (G × G) => Agrees π ρ ∧ π x = y) = 0 := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    rw [prob_def]
    have : univ.filter (fun π : Equiv.Perm (G × G) => Agrees π ρ ∧ π x = p.2) = ∅ := by
      ext π
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hA hxp
      apply hxρ
      have : π x = π p.1 := by rw [hxp, hA p hp]
      rw [π.injective this]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    simp [this]
  have s1 : prob (fun π : Equiv.Perm (G × G) => Agrees (fwd π) h ∧
        freshBad (fun y y' : G × G => y.1 = y'.1) h x (fwd π x))
      = prob (fun π : Equiv.Perm (G × G) => Agrees π ρ ∧ π x ∈ Bf) := by
    apply prob_congr; intro π
    simp only [freshBad, fwd, hiff, hBf, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hA, -, p, hp, he⟩
      exact ⟨hA, p, List.mem_dedup.2 hp, he⟩
    · rintro ⟨hA, p, hp, he⟩
      exact ⟨hA, hx, p, List.mem_dedup.1 hp, he⟩
  have s2 : prob (fun π : Equiv.Perm (G × G) => Agrees π ρ ∧ π x ∈ Bf)
      = ∑ y ∈ Bf, prob (fun π : Equiv.Perm (G × G) => (Agrees π ρ ∧ π x ∈ Bf) ∧ π x = y) :=
    by
      have := prob_eq_sum (fun π : Equiv.Perm (G × G) => Agrees π ρ ∧ π x ∈ Bf) (fun π => π x) Bf
        (fun π h => h.2)
      exact this
  set c : ℝ := ((Fintype.card (G × G) - m : ℕ) : ℝ) with hc
  have s3 : ∑ y ∈ Bf, prob (fun π : Equiv.Perm (G × G) => (Agrees π ρ ∧ π x ∈ Bf) ∧ π x = y)
      = ∑ y ∈ Bf, (if y ∈ secs then 0 else P / c) := by
    refine sum_congr rfl fun y hy => ?_
    have e : prob (fun π : Equiv.Perm (G × G) => (Agrees π ρ ∧ π x ∈ Bf) ∧ π x = y)
        = prob (fun π : Equiv.Perm (G × G) => Agrees π ρ ∧ π x = y) := by
      apply prob_congr; intro π
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hy⟩, rfl⟩
    rw [e]
    split_ifs with hys
    · exact h0 y (by simpa [hsecs] using hys)
    · exact ht y (by simpa [hsecs] using hys)
  have s4 : ∑ y ∈ Bf, (if y ∈ secs then (0 : ℝ) else P / c)
      = ((Bf.filter (fun y => y ∉ secs)).card : ℝ) * (P / c) := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hcardF : (Bf.filter (fun y => y ∉ secs)).card ≤ m * Fintype.card G - m := by
    have : (Bf.filter (fun y => y ∉ secs)).card + secs.card = Bf.card := by
      rw [filter_not, show Bf.filter (· ∈ secs) = secs by
          ext y; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩]
      exact card_sdiff_add_card_eq_card hsub
    omega
  have hmN' : (m : ℝ) ≤ N := hmN
  have hmle : m ≤ m * Fintype.card G := Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hroomR : (m : ℝ) < N * N := by
    have := hroom; rw [Fintype.card_prod] at this; exact_mod_cast this
  have hcR : c = N * N - m := by
    rw [hc, Nat.cast_sub hroom.le, Fintype.card_prod]; push_cast; ring
  have hden : (0 : ℝ) < N * N - m := by linarith
  have hPn : 0 ≤ P := prob_nonneg _
  have hlen' : (m : ℝ) ≤ h.length := by exact_mod_cast hlen
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hF : ((Bf.filter (fun y => y ∉ secs)).card : ℝ) ≤ m * N - m := by
    have : ((Bf.filter (fun y => y ∉ secs)).card : ℝ) ≤ ((m * Fintype.card G - m : ℕ) : ℝ) := by
      exact_mod_cast hcardF
    rw [Nat.cast_sub hmle] at this; push_cast at this; exact this
  have key : (m * N - m) / (N * N - m) ≤ m / N := by
    rw [div_le_div_iff₀ hden hN]
    nlinarith [mul_nonneg hm0 (sub_nonneg.2 hmN')]
  have key2 : (m : ℝ) / N ≤ h.length / N := div_le_div_of_nonneg_right hlen' hN.le
  rw [s1, s2, s3, s4, hcR]
  calc ((Bf.filter (fun y => y ∉ secs)).card : ℝ) * (P / (N * N - m))
      ≤ (m * N - m) * (P / (N * N - m)) :=
        mul_le_mul_of_nonneg_right hF (div_nonneg hPn hden.le)
    _ = ((m * N - m) / (N * N - m)) * P := by ring
    _ ≤ (m / N) * P := mul_le_mul_of_nonneg_right key hPn
    _ ≤ _ := mul_le_mul_of_nonneg_right key2 hPn

lemma qq_nonneg (q : ℕ) : 0 ≤ (q : ℝ) * (q - 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith

lemma qq_mono {m q : ℕ} (h : m ≤ q) : (m : ℝ) * (m - 1) ≤ (q : ℝ) * (q - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using qq_nonneg q
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (m : ℝ) ≤ q := by exact_mod_cast h
    nlinarith

lemma sum_range_div (q : ℕ) (c : ℝ) :
    ∑ j ∈ range q, (j : ℝ) / c = (q : ℝ) * (q - 1) / (2 * c) := by
  rw [← sum_div]
  have h := sum_range_id_mul_two q
  have h2 : (∑ i ∈ range q, (i : ℝ)) = (q : ℝ) * (q - 1) / 2 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    have : ((∑ i ∈ range q, i : ℕ) : ℝ) * 2 = (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this; linarith
  rw [h2]; ring

/-- The combination step of the H-coefficient ratio. -/
lemma ratio_combine {I K R a b A B : ℝ} (hI : 0 ≤ I) (hR0 : 0 ≤ R)
    (hR : (1 - a) * K ≤ R) (hK : (1 - b) * I ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ A) (hB : b ≤ B) : (1 - (A + B)) * I ≤ R := by
  by_cases hneg : 1 - (A + B) ≤ 0
  · nlinarith
  push Not at hneg
  have h1 : 0 < 1 - a := by linarith
  calc (1 - (A + B)) * I ≤ (1 - a) * ((1 - b) * I) := by
        nlinarith [mul_nonneg (mul_nonneg ha hb) hI, mul_nonneg (sub_nonneg.2 hA) hI,
          mul_nonneg (sub_nonneg.2 hB) hI]
    _ ≤ (1 - a) * K := mul_le_mul_of_nonneg_left hK h1.le
    _ ≤ R := hR

theorem three_round_proof (D : Dist (G × G) (G × G)) (q : ℕ) (hq : D.QueryBounded q) :
    prpAdv 3 D ≤ (q : ℝ) * (q - 1) / Fintype.card G
      + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2) := by
  classical
  have hN : (0 : ℝ) < N := N_pos
  set r : G × G → G × G → Prop := fun y y' => y.1 = y'.1 with hr
  have hrs : ∀ a b, r a b → r b a := fun a b h => h.symm
  set A : ℝ := (q : ℝ) * (q - 1) / (2 * N) with hA
  set B : ℝ := (q : ℝ) * (q - 1) / (2 * N ^ 2) with hB
  have hA0 : 0 ≤ A := div_nonneg (qq_nonneg q) (by positivity)
  have hB0 : 0 ≤ B := div_nonneg (qq_nonneg q) (by positivity)
  have key := hcoeff_proof D (fun f : Fin 3 → G → G => fwd (feistel f))
    (fun π : Equiv.Perm (G × G) => fwd π) (fun τ => ¬ Coll r τ) (A + B) A
    (add_nonneg hA0 hB0) ?_ ?_
  · unfold prpAdv
    refine le_trans key (le_of_eq ?_)
    rw [hA, hB]; field_simp; ring
  · -- ratio for good transcripts
    intro π0 hgood
    set τ := D.transcript (fwd π0) with hτ
    have hA0' : Agrees π0 τ := OComp.transcript_agrees D (fwd π0)
    obtain ⟨hiff, hfst, hsnd, hlen, hAρ⟩ := dedup_facts π0 τ hA0'
    set ρ := τ.dedup with hρ
    set m := ρ.length with hm
    have hmq : m ≤ q := hlen.trans (hq _)
    have h2 : (ρ.map (fun p => p.2.1)).Nodup := by
      refine List.Nodup.map_on ?_ (List.nodup_dedup τ)
      intro p hp p' hp' he
      by_contra hne
      exact hgood ⟨p, List.mem_dedup.1 hp, p', List.mem_dedup.1 hp', hne, he⟩
    have hmM : m ≤ Fintype.card (G × G) := by
      have := hsnd.length_le_card; simpa [hm] using this
    have hI : prob (fun π : Equiv.Perm (G × G) => ∀ p ∈ τ, fwd π p.1 = p.2)
        = ∏ i ∈ range m, ((Fintype.card (G × G) : ℝ) - i)⁻¹ := by
      rw [← prob_perm_agrees ρ hfst hsnd]
      exact prob_congr fun π => hiff π
    have hRe : prob (fun f : Fin 3 → G → G => ∀ p ∈ τ, fwd (feistel f) p.1 = p.2)
        = prob (fun f : Fin 3 → G → G => Agrees (feistel f) ρ) :=
      prob_congr fun f => hiff (feistel f)
    rw [hI, hRe]
    have hreal := real3 ρ hfst h2
    have hideal := ideal_ratio (Fintype.card (G × G)) m hmM
    have hMN : ((Fintype.card (G × G) : ℕ) : ℝ) = N ^ 2 := card_GG
    rw [hMN] at hideal
    have hpow : ((N ^ 2)⁻¹) ^ m = (N⁻¹) ^ (2 * m) := by rw [pow_mul, inv_pow, inv_pow, inv_pow]
    rw [hpow] at hideal
    rw [hMN]
    refine ratio_combine (prod_nonneg fun i hi => ?_) (prob_nonneg _) hreal hideal
      (div_nonneg (qq_nonneg m) (by positivity)) (div_nonneg (qq_nonneg m) (by positivity))
      (div_le_div_of_nonneg_right (qq_mono hmq) (by positivity))
      (div_le_div_of_nonneg_right (qq_mono hmq) (by positivity))
    simp at hi
    have : (i : ℝ) < N ^ 2 := by
      rw [← hMN]; exact_mod_cast (by omega : i < Fintype.card (G × G))
    exact inv_nonneg.2 (by linarith)
  · -- bad transcripts are rare
    have hδ : ∀ (h : List ((G × G) × (G × G))) (x : G × G),
        ∑ π : Equiv.Perm (G × G), ind (fun π => Agrees (fwd π) h ∧ freshBad r h x (fwd π x)) π
          ≤ (fun j : ℕ => (j : ℝ) / N) h.length
            * ∑ π : Equiv.Perm (G × G), ind (fun π => Agrees (fwd π) h) π := by
      intro h x
      rw [sum_ind_eq_prob_mul, sum_ind_eq_prob_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (step_left h x) (by positivity)
    have hU := prob_badIn_le (fun π : Equiv.Perm (G × G) => fwd π) (freshBad r)
      (fun j => (j : ℝ) / N) (fun j => by positivity) hδ D q hq
    rw [sum_range_div] at hU
    refine le_trans (prob_mono ?_) hU
    intro π hπ
    simp only [not_not] at hπ
    rcases coll_badIn r hrs (fwd π) D [] (by simp [Agrees]) (by simpa using hπ) with h | h
    · obtain ⟨p, hp, _⟩ := h; simp at hp
    · exact h

end LubyRackoff


namespace LubyRackoff

open Finset

section Fresh
variable {β : Type} [Fintype β] [DecidableEq β]

/-- A fresh query to a uniform permutation lands in `S` with probability at most
`|S| / (|β| - m)`, relative to an injective history of length `m`. -/
lemma prob_fresh_le (ρ : List (β × β)) (hfst : (ρ.map Prod.fst).Nodup)
    (hsnd : (ρ.map Prod.snd).Nodup) (x : β) (hx : x ∉ ρ.map Prod.fst) (S : Finset β) :
    prob (fun π : Equiv.Perm β => Agrees π ρ ∧ π x ∈ S)
      ≤ S.card * (prob (fun π : Equiv.Perm β => Agrees π ρ)
          / ((Fintype.card β - ρ.length : ℕ) : ℝ)) := by
  classical
  have hroom : ρ.length < Fintype.card β := by
    have h1 := (x :: ρ.map Prod.fst).toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup (List.nodup_cons.2 ⟨hx, hfst⟩)] at h1
    simpa using h1
  have hpos : (0 : ℝ) < ((Fintype.card β - ρ.length : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hroom
  rw [prob_eq_sum (fun π : Equiv.Perm β => Agrees π ρ ∧ π x ∈ S) (fun π => π x) S
    (fun π h => h.2)]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  have e : prob (fun π : Equiv.Perm β => (Agrees π ρ ∧ π x ∈ S) ∧ π x = y)
      = prob (fun π : Equiv.Perm β => Agrees π ((x, y) :: ρ)) := by
    apply prob_congr; intro π
    simp only [Agrees, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨h1, h2 ▸ hy⟩, h2⟩
  rw [e]
  by_cases hys : y ∈ ρ.map Prod.snd
  · have : prob (fun π : Equiv.Perm β => Agrees π ((x, y) :: ρ)) = 0 := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hys
      rw [prob_def]
      have : univ.filter (fun π : Equiv.Perm β => Agrees π ((x, p.2) :: ρ)) = ∅ := by
        ext π
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hA
        apply hx
        have h1 := hA (x, p.2) (by simp)
        have h2 := hA p (by simp [hp])
        have : π x = π p.1 := by simp only at h1; rw [h1, h2]
        rw [π.injective this]; exact List.mem_map.2 ⟨p, hp, rfl⟩
      simp [this]
    rw [this]; exact div_nonneg (prob_nonneg _) hpos.le
  · have := prob_perm_cons ρ x hx y hys
    rw [List.toFinset_card_of_nodup hsnd, List.length_map] at this
    rw [le_div_iff₀ hpos, this]

lemma agrees_symm_iff (π : Equiv.Perm β) (ρ : List (β × β)) :
    Agrees π ρ ↔ Agrees π.symm (ρ.map Prod.swap) := by
  constructor
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← h q hq]; simp
  · intro h p hp
    have := h p.swap (List.mem_map.2 ⟨p, hp, rfl⟩)
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    rw [← this]; simp

/-- Inverse version of `prob_fresh_le`. -/
lemma prob_fresh_inv_le (ρ : List (β × β)) (hfst : (ρ.map Prod.fst).Nodup)
    (hsnd : (ρ.map Prod.snd).Nodup) (c : β) (hc : c ∉ ρ.map Prod.snd) (W : Finset β) :
    prob (fun π : Equiv.Perm β => Agrees π ρ ∧ π.symm c ∈ W)
      ≤ W.card * (prob (fun π : Equiv.Perm β => Agrees π ρ)
          / ((Fintype.card β - ρ.length : ℕ) : ℝ)) := by
  have e1 : prob (fun π : Equiv.Perm β => Agrees π ρ ∧ π.symm c ∈ W)
      = prob (fun σ : Equiv.Perm β => Agrees σ (ρ.map Prod.swap) ∧ σ c ∈ W) := by
    apply prob_eq_of_equiv (⟨Equiv.symm, Equiv.symm, fun e => e.symm_symm, fun e => e.symm_symm⟩ : Equiv.Perm β ≃ Equiv.Perm β)
    intro π
    rw [agrees_symm_iff]; simp only [Equiv.coe_fn_mk]
  have e2 : prob (fun π : Equiv.Perm β => Agrees π ρ)
      = prob (fun σ : Equiv.Perm β => Agrees σ (ρ.map Prod.swap)) := by
    apply prob_eq_of_equiv (⟨Equiv.symm, Equiv.symm, fun e => e.symm_symm, fun e => e.symm_symm⟩ : Equiv.Perm β ≃ Equiv.Perm β)
    intro π; rw [agrees_symm_iff]; simp only [Equiv.coe_fn_mk]
  rw [e1, e2]
  have := prob_fresh_le (ρ.map Prod.swap) (by simpa [List.map_map, Function.comp_def] using hsnd)
    (by simpa [List.map_map, Function.comp_def] using hfst) c
    (by simpa [List.map_map, Function.comp_def] using hc) W
  simpa using this

end Fresh

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

lemma card_column (a : G) : (univ.filter (fun z : G × G => z.1 = a)).card = Fintype.card G := by
  have : univ.filter (fun z : G × G => z.1 = a) = {a} ×ˢ univ := by
    ext z; simp [Prod.ext_iff, eq_comm]
  rw [this, card_product, card_singleton, one_mul, card_univ]

lemma card_row (a : G) : (univ.filter (fun z : G × G => z.2 = a)).card = Fintype.card G := by
  have : univ.filter (fun z : G × G => z.2 = a) = univ ×ˢ {a} := by
    ext z; simp [Prod.ext_iff, eq_comm]
  rw [this, card_product, card_singleton, mul_one, card_univ]

lemma prob_true_eq_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) (h : ∀ ω, P ω) :
    prob P = 1 := by
  classical
  rw [prob_def]
  have : univ.filter P = univ := by ext ω; simp [h ω]
  rw [this, card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

lemma one_lt_N [Nontrivial G] : (1 : ℝ) < N := by exact_mod_cast Fintype.one_lt_card

/-- Ideal side of the two-round attack. -/
lemma two_point_column (a b : G × G) (hab : a ≠ b) (x : G) :
    prob (fun π : Equiv.Perm (G × G) => (π b).1 - (π a).1 = x)
      ≤ N / (N ^ 2 - 1) := by
  classical
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  rw [prob_eq_sum (fun π : Equiv.Perm (G × G) => (π b).1 - (π a).1 = x) (fun π => π a) univ
    (by simp)]
  have hterm : ∀ y : G × G, prob (fun π : Equiv.Perm (G × G) =>
      (π b).1 - (π a).1 = x ∧ π a = y) ≤ N * ((N ^ 2)⁻¹ / (N ^ 2 - 1)) := by
    intro y
    have e : prob (fun π : Equiv.Perm (G × G) => (π b).1 - (π a).1 = x ∧ π a = y)
        = prob (fun π : Equiv.Perm (G × G) => Agrees π [(a, y)] ∧
            π b ∈ univ.filter (fun z : G × G => z.1 = y.1 + x)) := by
      apply prob_congr; intro π
      simp only [Agrees, List.mem_singleton, forall_eq, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨rfl, by rw [← h1]; abel⟩
      · rintro ⟨h1, h2⟩; refine ⟨?_, h1⟩; rw [h2, h1]; abel
    rw [e]
    refine (prob_fresh_le [(a, y)] (by simp) (by simp) b (by simpa using hab.symm) _).trans ?_
    rw [card_column, prob_perm_agrees [(a, y)] (by simp) (by simp)]
    simp only [List.length_cons, List.length_nil, zero_add, range_one, prod_singleton,
      Nat.cast_zero, sub_zero]
    rw [Fintype.card_prod, Nat.cast_sub (by
      have : 1 ≤ Fintype.card G * Fintype.card G := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega)]
    push_cast
    rw [sq]
  calc ∑ y : G × G, _ ≤ ∑ _y : G × G, N * ((N ^ 2)⁻¹ / (N ^ 2 - 1)) := sum_le_sum fun y _ => hterm y
    _ = N / (N ^ 2 - 1) := by
        rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        have : (0 : ℝ) < N := by linarith
        field_simp

lemma feistel2_apply (f : Fin 2 → G → G) (x : G × G) :
    feistel f x = (x.1 + f 0 x.2, x.2 + f 1 (x.1 + f 0 x.2)) := by
  simp [feistel, List.ofFn_succ, Equiv.trans_apply, round]

theorem two_round_attack_proof [Nontrivial G] :
    ∃ D : Dist (G × G) (G × G), D.QueryBounded 2 ∧
      1 - 2 / (Fintype.card G : ℝ) ≤ prpAdv 2 D := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  let D : Dist (G × G) (G × G) := OComp.query (0, 0) fun y =>
    OComp.query (x, 0) fun y' => OComp.ret (decide (y'.1 - y.1 = x))
  refine ⟨D, fun O => by simp [D, OComp.transcript], ?_⟩
  have hreal : prob (fun f : Fin 2 → G → G => D.eval (fwd (feistel f)) = true) = 1 :=
    prob_true_eq_one _ fun f => by
      simp only [D, OComp.eval, fwd, feistel2_apply, decide_eq_true_eq]
      abel
  have hideal : prob (fun π : Equiv.Perm (G × G) => D.eval (fwd π) = true) ≤ N / (N ^ 2 - 1) := by
    refine le_trans (le_of_eq ?_) (two_point_column (0, 0) (x, 0) (by simp [Prod.ext_iff, hx.symm]) x)
    apply prob_congr; intro π; simp only [D, OComp.eval, fwd]; exact decide_eq_true_iff
  have h1 := one_lt_N (G := G)
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card G)
  have hle : N / (N ^ 2 - 1) ≤ 2 / N := by
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
  unfold prpAdv adv
  rw [hreal]
  calc 1 - 2 / N ≤ 1 - prob (fun π : Equiv.Perm (G × G) => D.eval (fwd π) = true) := by linarith
    _ ≤ _ := le_abs_self _

end LubyRackoff


namespace LubyRackoff

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

omit [AddCommGroup G] [DecidableEq G] in
lemma card_GG_real : (Fintype.card (G × G) : ℝ) = N ^ 2 := by
  rw [Fintype.card_prod]; push_cast; ring

/-- Probability that a uniform permutation agrees with two distinct input/output pairs. -/
lemma prob_agrees_two {β : Type} [Fintype β] [DecidableEq β] (a b y1 y2 : β) (hab : a ≠ b)
    (hy : y1 ≠ y2) :
    prob (fun π : Equiv.Perm β => Agrees π [(b, y2), (a, y1)])
      = (Fintype.card β : ℝ)⁻¹ * ((Fintype.card β : ℝ) - 1)⁻¹ := by
  rw [prob_perm_agrees _ (by simp [hab.symm]) (by simp [hy.symm])]
  simp [prod_range_succ, mul_comm]

lemma prob_agrees_two_eq {β : Type} [Fintype β] [DecidableEq β] (a b y : β) (hab : a ≠ b)
    (Q : Equiv.Perm β → Prop) :
    prob (fun π : Equiv.Perm β => Agrees π [(b, y), (a, y)] ∧ Q π) = 0 := by
  classical
  rw [prob_def]
  have : univ.filter (fun π : Equiv.Perm β => Agrees π [(b, y), (a, y)] ∧ Q π) = ∅ := by
    ext π
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Agrees,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rintro ⟨⟨h1, h2⟩, -⟩
    exact hab (π.injective (h2.trans h1.symm))
  simp [this]

lemma feistel3_symm_apply (f : Fin 3 → G → G) (g : G) :
    let S1 := f 1 (f 0 0)
    let X2 := g + f 0 0
    let S2 := f 1 X2
    (feistel f).symm (S2, X2 + f 2 S2 - g) = (f 0 0 - f 0 (S2 - S1), S2 - S1) := by
  intro S1 X2 S2
  rw [Equiv.symm_apply_eq, feistel3_apply]
  simp only [S1, X2, S2, Prod.ext_iff]
  constructor
  · simp only [sub_add_cancel]
  · abel_nf

/-- The arithmetic at the end of the strong-PRP attack. -/
lemma strong_arith (n : ℝ) (hn : 3 ≤ n) :
    n ^ 2 * ((n ^ 2)⁻¹ * (n ^ 2 - 1)⁻¹)
      + n ^ 2 * n ^ 2 * (n * ((n ^ 2)⁻¹ * (n ^ 2 - 1)⁻¹ / (n ^ 2 - 2))) ≤ 2 / n := by
  have h1 : 0 < n ^ 2 - 2 := by nlinarith
  have h2 : 0 < n ^ 2 - 1 := by nlinarith
  have h0 : 0 < n := by linarith
  have e : n ^ 2 * ((n ^ 2)⁻¹ * (n ^ 2 - 1)⁻¹)
      + n ^ 2 * n ^ 2 * (n * ((n ^ 2)⁻¹ * (n ^ 2 - 1)⁻¹ / (n ^ 2 - 2)))
      = ((n ^ 2 - 2) + n ^ 3) / ((n ^ 2 - 1) * (n ^ 2 - 2)) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) h0]
  have : 0 ≤ n ^ 2 * ((n - 3) * (n + 2)) := by
    apply mul_nonneg (by positivity); apply mul_nonneg <;> linarith
  nlinarith

theorem three_round_not_strong_proof [Nontrivial G] :
    ∃ D : Dist ((G × G) ⊕ (G × G)) (G × G), D.QueryBounded 3 ∧
      1 - 2 / (Fintype.card G : ℝ) ≤ sprpAdv 3 D := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  let a : G × G := (0, 0)
  let b : G × G := (g, 0)
  have hab : a ≠ b := by simp [a, b, Prod.ext_iff, hg.symm]
  let D : Dist ((G × G) ⊕ (G × G)) (G × G) :=
    OComp.query (Sum.inl a) fun y1 =>
    OComp.query (Sum.inl b) fun y2 =>
    OComp.query (Sum.inr (y2.1, y2.2 - g)) fun w =>
    OComp.ret (decide (w.2 = y2.1 - y1.1))
  refine ⟨D, fun O => by simp [D, OComp.transcript], ?_⟩
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card G)
  -- real world: always succeeds
  have hreal : prob (fun f : Fin 3 → G → G => D.eval (both (feistel f)) = true) = 1 :=
    prob_true_eq_one _ fun f => by
      simp only [D, OComp.eval]
      apply decide_eq_true
      simp only [both, Sum.elim_inl, Sum.elim_inr]
      have h := feistel3_symm_apply f g
      simp only at h
      rw [feistel3_apply f b, feistel3_apply f a]
      simp only [a, b, zero_add, add_zero]
      rw [h]
  -- ideal world
  let s : G × G → G × G := fun y => (y.1, y.2 + g)
  let M : ℝ := Fintype.card (G × G)
  let Q : ℝ := M⁻¹ * (M - 1)⁻¹
  have hM : M = N ^ 2 := card_GG_real
  have hM4 : 4 ≤ M := by rw [hM]; nlinarith
  have hQ : 0 ≤ Q := by
    have : 0 < M - 1 := by linarith
    positivity
  have hterm : ∀ p : (G × G) × (G × G),
      prob (fun π : Equiv.Perm (G × G) => D.eval (both π) = true ∧ (π a, π b) = p)
        ≤ (if p.2 = s p.1 then Q else 0) + N * (Q / (M - 2)) := by
    rintro ⟨y1, y2⟩
    have hW : ∀ π : Equiv.Perm (G × G), (D.eval (both π) = true ∧ (π a, π b) = (y1, y2)) ↔
        (Agrees π [(b, y2), (a, y1)] ∧
          π.symm (y2.1, y2.2 - g) ∈ univ.filter (fun z : G × G => z.2 = y2.1 - y1.1)) := by
      intro π
      simp only [D, OComp.eval]
      rw [decide_eq_true_iff]
      simp only [both, Sum.elim_inl, Sum.elim_inr,
        Agrees, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, h⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨h, rfl, rfl⟩
    rw [prob_congr hW]
    have hN0 : 0 ≤ N * (Q / (M - 2)) := by
      have : 0 < M - 2 := by linarith
      positivity
    by_cases hy : y1 = y2
    · subst hy; rw [prob_agrees_two_eq a b y1 hab]
      split_ifs <;> linarith
    have hP := prob_agrees_two a b y1 y2 hab hy
    by_cases hs : y2 = s y1
    · simp only [hs, if_true]
      calc _ ≤ prob (fun π : Equiv.Perm (G × G) => Agrees π [(b, s y1), (a, y1)]) :=
            prob_mono fun π h => h.1
        _ = Q := by rw [← hs]; exact hP
        _ ≤ _ := by linarith
    · simp only [hs, if_false, zero_add]
      have hc : (y2.1, y2.2 - g) ∉ [(b, y2), (a, y1)].map Prod.snd := by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false, not_or]
        constructor
        · simp [Prod.ext_iff, hg]
        · intro h; apply hs
          simp only [s, Prod.ext_iff] at h ⊢
          exact ⟨h.1, by rw [← h.2]; abel⟩
      refine (prob_fresh_inv_le _ (by simp [hab.symm]) (by simp [Ne.symm hy]) _ hc _).trans
        (le_of_eq ?_)
      rw [card_row, hP]
      have hcast : ((Fintype.card (G × G) - [(b, y2), (a, y1)].length : ℕ) : ℝ) = M - 2 := by
        simp only [List.length_cons, List.length_nil]
        rw [Nat.cast_sub (by
          have : (4 : ℝ) ≤ Fintype.card (G × G) := hM4
          exact_mod_cast (by linarith : (2 : ℝ) ≤ Fintype.card (G × G)))]
        simp [M]
      rw [hcast]
  have hideal : prob (fun π : Equiv.Perm (G × G) => D.eval (both π) = true) ≤
      M * Q + M * M * (N * (Q / (M - 2))) := by
    rw [prob_eq_sum (fun π : Equiv.Perm (G × G) => D.eval (both π) = true) (fun π => (π a, π b))
      univ (by simp)]
    refine (sum_le_sum fun p _ => hterm p).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod]
    push_cast; simp only [M, Fintype.card_prod]; push_cast; ring
  unfold sprpAdv adv
  rw [hreal]
  by_cases h3 : (3 : ℝ) ≤ N
  · have hb : M * Q + M * M * (N * (Q / (M - 2))) ≤ 2 / N := by
      simp only [Q, hM]; exact strong_arith N h3
    calc 1 - 2 / N ≤ 1 - prob (fun π : Equiv.Perm (G × G) => D.eval (both π) = true) := by
          linarith
      _ ≤ _ := le_abs_self _
  · have : N = 2 := by
      have : Fintype.card G < 3 := by exact_mod_cast not_le.1 h3
      have : 2 ≤ Fintype.card G := Fintype.one_lt_card
      have : Fintype.card G = 2 := by omega
      exact_mod_cast this
    rw [this]; norm_num

end LubyRackoff


namespace LubyRackoff

open Finset

namespace OComp

variable {X Y α : Type}

/-- Non-adaptively query the points `xs 0, …, xs (n-1)` and apply `k` to the answers. -/
def queryFin : (n : ℕ) → (Fin n → X) → ((Fin n → Y) → α) → OComp X Y α
  | 0, _, k => ret (k Fin.elim0)
  | n + 1, xs, k => query (xs 0) fun y => queryFin n (fun i => xs i.succ) fun ys => k (Fin.cons y ys)

lemma eval_queryFin (O : X → Y) : ∀ (n : ℕ) (xs : Fin n → X) (k : (Fin n → Y) → α),
    (queryFin n xs k).eval O = k (fun i => O (xs i))
  | 0, xs, k => by
      simp only [queryFin, eval]; congr 1; funext i; exact i.elim0
  | n + 1, xs, k => by
      simp only [queryFin, eval]
      rw [eval_queryFin O n]
      congr 1; funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma length_queryFin (O : X → Y) : ∀ (n : ℕ) (xs : Fin n → X) (k : (Fin n → Y) → α),
    ((queryFin n xs k).transcript O).length = n
  | 0, xs, k => by simp [queryFin, transcript]
  | n + 1, xs, k => by simp [queryFin, transcript, length_queryFin O n]

end OComp

/-- Restricting a uniform function to `n` distinct points gives a uniform `Fin n → B`. -/
lemma prob_restrict {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Nonempty B] {n : ℕ} (X : Fin n → A) (hX : Function.Injective X)
    (P : (Fin n → B) → Prop) :
    prob (fun f : A → B => P (fun i => f (X i))) = prob P := by
  classical
  rw [prob_eq_sum (fun f : A → B => P (fun i => f (X i))) (fun f => fun i => f (X i)) univ
    (by simp)]
  have hterm : ∀ g : Fin n → B,
      prob (fun f : A → B => P (fun i => f (X i)) ∧ (fun i => f (X i)) = g)
        = ind P g * ((Fintype.card B : ℝ)⁻¹) ^ n := by
    intro g
    by_cases hg : P g
    · have e : prob (fun f : A → B => P (fun i => f (X i)) ∧ (fun i => f (X i)) = g)
          = prob (fun f : A → B => Agrees f (List.ofFn fun i => (X i, g i))) := by
        apply prob_congr; intro f
        simp only [Agrees, List.forall_mem_ofFn_iff]
        constructor
        · rintro ⟨-, h⟩ i; exact congrFun h i
        · intro h
          have : (fun i => f (X i)) = g := funext h
          exact ⟨this ▸ hg, this⟩
      rw [e, prob_fun_agrees _ (by rw [List.map_ofFn]; exact List.nodup_ofFn.2 hX),
        List.length_ofFn]
      simp [ind, hg]
    · have e : prob (fun f : A → B => P (fun i => f (X i)) ∧ (fun i => f (X i)) = g) = 0 := by
        refine le_antisymm (le_trans (prob_mono (Q := fun _ => False) ?_) (by simp [prob_def]))
          (prob_nonneg _)
        rintro f ⟨h1, h2⟩; exact hg (h2 ▸ h1)
      rw [e]; simp [ind, hg]
  rw [sum_congr rfl fun g _ => hterm g, ← sum_mul, prob_eq_sum_ind, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  rw [inv_pow, div_eq_mul_inv]

lemma prob_injective {B : Type} [Fintype B] [DecidableEq B] (n : ℕ) :
    prob (fun g : Fin n → B => Function.Injective g)
      = ((Fintype.card B).descFactorial n : ℝ) / (Fintype.card B : ℝ) ^ n := by
  classical
  rw [prob_def]
  have : (univ.filter (fun g : Fin n → B => Function.Injective g)).card
      = Fintype.card (Fin n ↪ B) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
  rw [this, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin]
  push_cast; rfl

lemma descFactorial_div (n q : ℕ) (hq : q ≤ n) (hn : 0 < n) :
    ((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q = ∏ i ∈ range q, (1 - (i : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [show (n : ℝ) ^ q = ∏ _i ∈ range q, (n : ℝ) by rw [prod_const, card_range]]
  rw [← prod_div_distrib]
  refine prod_congr rfl fun i hi => ?_
  have : i ≤ n := by simp at hi; omega
  rw [Nat.cast_sub this]
  field_simp

lemma prod_one_sub_le (t : ℕ → ℝ) (m : ℕ) (h0 : ∀ i < m, 0 ≤ t i) (h1 : ∀ i < m, t i ≤ 1) :
    ∏ i ∈ range m, (1 - t i) ≤ 1 - ∑ i ∈ range m, t i + (∑ i ∈ range m, t i) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have ih' := ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
    have ha0 := h0 m (by omega)
    have ha1 := h1 m (by omega)
    have hS : 0 ≤ ∑ i ∈ range m, t i := sum_nonneg fun i hi => h0 i (by simp at hi; omega)
    calc (∏ i ∈ range m, (1 - t i)) * (1 - t m)
        ≤ (1 - ∑ i ∈ range m, t i + (∑ i ∈ range m, t i) ^ 2 / 2) * (1 - t m) :=
          mul_le_mul_of_nonneg_right ih' (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg ha0 (sq_nonneg (∑ i ∈ range m, t i))]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

/-- Collision probability for `q` values of a uniform function at distinct points. -/
lemma prob_no_coll (q : ℕ) (hq : q ≤ Fintype.card G) (X : Fin q → G) (hX : Function.Injective X) :
    prob (fun f : G → G => Function.Injective (fun i => f (X i)))
      = ∏ i ∈ range q, (1 - (i : ℝ) / N) := by
  rw [prob_restrict X hX (fun g => Function.Injective g), prob_injective,
    descFactorial_div _ _ hq Fintype.card_pos]

theorem birthday_attack_proof (q : ℕ) (hN : 8 ≤ Fintype.card G)
    (hq : q * (q - 1) ≤ Fintype.card G) :
    ∃ D : Dist (G × G) (G × G), D.QueryBounded q ∧
      (q : ℝ) * (q - 1) / (4 * Fintype.card G) ≤ prpAdv 3 D := by
  classical
  have hqN : q ≤ Fintype.card G := by
    rcases Nat.lt_or_ge q 2 with h | h
    · omega
    · calc q ≤ q * (q - 1) := Nat.le_mul_of_pos_right q (by omega)
        _ ≤ _ := hq
  obtain ⟨L⟩ : Nonempty (Fin q ↪ G) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hqN)
  let xs : Fin q → G × G := fun i => (L i, 0)
  let acc : (Fin q → G × G) → Bool := fun ys =>
    decide (∃ j : Fin q, ∃ i ∈ Iio j, (ys i).1 = (ys j).1 ∧ (ys i).2 - (ys j).2 = L i - L j)
  let D : Dist (G × G) (G × G) := OComp.queryFin q xs acc
  refine ⟨D, fun O => (OComp.length_queryFin O q xs acc).le, ?_⟩
  have heval : ∀ O : G × G → G × G, D.eval O = acc (fun i => O (xs i)) :=
    fun O => OComp.eval_queryFin O q xs acc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  set Qr : ℝ := (q : ℝ) * (q - 1) with hQr
  have hQ0 : 0 ≤ Qr := qq_nonneg q
  have hQN : Qr ≤ N := by
    rcases Nat.eq_zero_or_pos q with h0 | hq0
    · simp [hQr, h0]
    · have : ((q * (q - 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast hq
      rw [Nat.cast_mul, Nat.cast_sub hq0] at this
      simpa [hQr] using this
  -- real world
  have hsum : ∑ i ∈ range q, (i : ℝ) / N = Qr / (2 * N) := sum_range_div q N
  have hreal : Qr / (2 * N) - (Qr / (2 * N)) ^ 2 / 2
      ≤ prob (fun f : Fin 3 → G → G => D.eval (fwd (feistel f)) = true) := by
    have hsub : ∀ f : Fin 3 → G → G, ¬ Function.Injective (fun i => f 1 (L i + f 0 0)) →
        D.eval (fwd (feistel f)) = true := by
      intro f hf
      rw [heval]
      apply decide_eq_true
      have key : ∀ i j : Fin q, f 1 (L i + f 0 0) = f 1 (L j + f 0 0) →
          (fwd (feistel f) (xs i)).1 = (fwd (feistel f) (xs j)).1 ∧
          (fwd (feistel f) (xs i)).2 - (fwd (feistel f) (xs j)).2 = L i - L j := by
        intro i j h
        simp only [fwd, xs, feistel3_apply, zero_add]
        rw [h]
        exact ⟨rfl, by abel⟩
      simp only [Function.Injective, not_forall] at hf
      obtain ⟨a, b, hab, hne⟩ := hf
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨b, a, mem_Iio.2 h, key a b hab⟩
      · exact ⟨a, b, mem_Iio.2 h, key b a hab.symm⟩
    have hinj : prob (fun f : Fin 3 → G → G => Function.Injective (fun i => f 1 (L i + f 0 0)))
        = ∏ i ∈ range q, (1 - (i : ℝ) / N) := by
      rw [prob_transfer (fin3Equiv (G → G))]
      simp only [fin3Equiv_symm_0, fin3Equiv_symm_1]
      have := prob_cond (A := G → G) (B := (G → G) × (G → G)) (fun _ => True)
        (fun f0 f12 => Function.Injective (fun i => f12.1 (L i + f0 0)))
        (∏ i ∈ range q, (1 - (i : ℝ) / N)) (fun f0 _ => by
          rw [show (fun f12 : (G → G) × (G → G) => Function.Injective (fun i => f12.1 (L i + f0 0)))
              = (fun f12 => Function.Injective (fun i => f12.1 (L i + f0 0)) ∧ True) by
                funext f12; simp]
          rw [prob_prod_indep (fun f1 : G → G => Function.Injective (fun i => f1 (L i + f0 0)))
            (fun _ => True), prob_true_eq_one (fun _ : G → G => True) (fun _ => trivial), mul_one]
          exact prob_no_coll q hqN (fun i => L i + f0 0)
            (fun i j h => L.injective (add_right_cancel h)))
      rw [prob_true_eq_one (fun _ : G → G => True) (fun _ => trivial), one_mul] at this
      rw [← this]
      apply prob_congr; intro x; simp
    have hle : ∏ i ∈ range q, (1 - (i : ℝ) / N)
        ≤ 1 - Qr / (2 * N) + (Qr / (2 * N)) ^ 2 / 2 := by
      have := prod_one_sub_le (fun i => (i : ℝ) / N) q (fun i _ => by positivity)
        (fun i hi => by
          rw [div_le_one hNpos]
          have : (i : ℝ) < q := by exact_mod_cast hi
          have : (q : ℝ) ≤ N := by exact_mod_cast hqN
          linarith)
      rwa [hsum] at this
    calc Qr / (2 * N) - (Qr / (2 * N)) ^ 2 / 2
        ≤ 1 - prob (fun f : Fin 3 → G → G => Function.Injective (fun i => f 1 (L i + f 0 0))) := by
          rw [hinj]; linarith
      _ = prob (fun f : Fin 3 → G → G => ¬ Function.Injective (fun i => f 1 (L i + f 0 0))) :=
          (prob_not _).symm
      _ ≤ _ := prob_mono hsub
  -- ideal world
  set M : ℝ := ((Fintype.card (G × G) : ℕ) : ℝ) with hMdef
  have hM : M = N ^ 2 := card_GG_real
  have hM1 : 0 < M - 1 := by rw [hM]; nlinarith
  have hpair : ∀ i j : Fin q, i ≠ j → prob (fun π : Equiv.Perm (G × G) =>
      (π (xs i)).1 = (π (xs j)).1 ∧ (π (xs i)).2 - (π (xs j)).2 = L i - L j) = (M - 1)⁻¹ := by
    intro i j hij
    have hd : L i - L j ≠ 0 := sub_ne_zero.2 (L.injective.ne hij)
    have hxs : xs i ≠ xs j := by
      simp only [xs, ne_eq, Prod.mk.injEq, and_true]; exact L.injective.ne hij
    rw [prob_eq_sum _ (fun π : Equiv.Perm (G × G) => π (xs i)) univ (by simp)]
    have hterm : ∀ y : G × G, prob (fun π : Equiv.Perm (G × G) =>
        ((π (xs i)).1 = (π (xs j)).1 ∧ (π (xs i)).2 - (π (xs j)).2 = L i - L j) ∧ π (xs i) = y)
        = M⁻¹ * (M - 1)⁻¹ := by
      intro y
      have hy : y ≠ (y.1, y.2 - (L i - L j)) := by
        simp only [ne_eq, Prod.ext_iff, true_and]; intro h
        exact hd (by
          have : y.2 - (y.2 - (L i - L j)) = 0 := by rw [← h]; simp
          simpa using this)
      rw [← prob_agrees_two (xs i) (xs j) y (y.1, y.2 - (L i - L j)) hxs hy]
      apply prob_congr; intro π
      simp only [Agrees, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        refine ⟨?_, rfl⟩
        rw [Prod.ext_iff]; refine ⟨h1.symm, ?_⟩
        simp only; rw [← h2]; abel
      · rintro ⟨h1, rfl⟩
        rw [h1]; refine ⟨⟨rfl, ?_⟩, rfl⟩
        simp only; abel
    rw [sum_congr rfl fun y _ => hterm y, sum_const, card_univ, nsmul_eq_mul]
    have : M ≠ 0 := by linarith
    rw [← hMdef]; field_simp
  have hideal : prob (fun π : Equiv.Perm (G × G) => D.eval (fwd π) = true)
      ≤ Qr / (2 * (M - 1)) := by
    calc _ ≤ prob (fun π : Equiv.Perm (G × G) => ∃ j ∈ (univ : Finset (Fin q)), ∃ i ∈ Iio j,
            (π (xs i)).1 = (π (xs j)).1 ∧ (π (xs i)).2 - (π (xs j)).2 = L i - L j) := by
          apply prob_mono; intro π h
          rw [heval] at h
          have := of_decide_eq_true h
          obtain ⟨j, i, hi, hE⟩ := this
          exact ⟨j, mem_univ _, i, hi, hE⟩
      _ ≤ ∑ j : Fin q, prob (fun π : Equiv.Perm (G × G) => ∃ i ∈ Iio j,
            (π (xs i)).1 = (π (xs j)).1 ∧ (π (xs i)).2 - (π (xs j)).2 = L i - L j) :=
          prob_exists_le _ _
      _ ≤ ∑ j : Fin q, ∑ i ∈ Iio j, (M - 1)⁻¹ := by
          refine sum_le_sum fun j _ => (prob_exists_le _ _).trans (le_of_eq ?_)
          refine sum_congr rfl fun i hi => hpair i j (ne_of_lt (mem_Iio.1 hi))
      _ = Qr / (2 * (M - 1)) := by
          simp only [sum_const, Fin.card_Iio, nsmul_eq_mul]
          rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * (M - 1)⁻¹) q]
          simp only [← div_eq_mul_inv]
          rw [sum_range_div]
  -- combine
  unfold prpAdv adv
  have h1 : (Qr / (2 * N)) ^ 2 / 2 ≤ Qr / (8 * N) := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Qr ^ 2 ≤ Qr * N := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 8 * N * N)]
  have h2 : Qr / (2 * (M - 1)) ≤ Qr / (8 * N) := by
    apply div_le_div_of_nonneg_left hQ0 (by positivity)
    rw [hM]; nlinarith
  have h3 : Qr / (4 * N) = Qr / (2 * N) - Qr / (8 * N) - Qr / (8 * N) := by
    field_simp; ring
  calc Qr / (4 * N) ≤ prob (fun f : Fin 3 → G → G => D.eval (fwd (feistel f)) = true)
        - prob (fun π : Equiv.Perm (G × G) => D.eval (fwd π) = true) := by linarith
    _ ≤ _ := le_abs_self _

end LubyRackoff

open LubyRackoff

theorem solution {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (q : ℕ)
    (hN : 8 ≤ Fintype.card G) (hq : q * (q - 1) ≤ Fintype.card G) :
    ∃ D : Dist (G × G) (G × G), D.QueryBounded q ∧
      (q : ℝ) * (q - 1) / (4 * Fintype.card G) ≤ prpAdv 3 D :=
  birthday_attack_proof q hN hq
