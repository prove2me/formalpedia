-- Prove2me | solution 1 for RandAKR.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T09:07:51.980241+00:00
-- url     : https://prove2.me/submissions/8d3e3106-be10-4128-b1ef-7a45eed5d80d

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph
import Theorems.hex_11.hex_0d.Thm_RandAKR_lemma_7
import Theorems.hex_0b.hex_29.Thm_RandAKR_lemma_8
import Definitions.hex_67.hex_22.Def_RandAKR_Query
import Definitions.hex_69.hex_c8.Def_RandAKR_Restriction

namespace RandAKR.Aux
open RandAKR

/-! ### Boolean-algebra layer: signs, restrictions, symmetries -/
section BA
variable {B : Type} [BooleanAlgebra B]

theorem bool_ne_true {b : Bool} : b ≠ true ↔ b = false := by cases b <;> simp

theorem dual_mono {h : B → Bool} (hm : Monotone h) : Monotone (dual h) := by
  intro X Y hXY
  have := hm (compl_le_compl hXY)
  unfold dual
  revert this
  cases h Xᶜ <;> cases h Yᶜ <;> simp

theorem signed_mono {h : B → Bool} (hm : Monotone h) (s : Bool) : Monotone (signed h s) := by
  cases s
  · exact dual_mono hm
  · exact hm

theorem signed_not (h : B → Bool) (s : Bool) (X : B) : signed h (!s) X = !signed h s Xᶜ := by
  cases s <;> simp [signed, dual]

theorem disj_bg (ρ : Restriction B) (s : Bool) : Disjoint ρ.free (ρ.background s) := by
  cases s
  · exact disjoint_compl_right.mono_left le_sup_left
  · exact ρ.disjoint

theorem bg_not (ρ : Restriction B) (s : Bool) : ρ.background (!s) = (ρ.free ⊔ ρ.background s)ᶜ := by
  cases s
  · have : ρ.free ⊔ (ρ.free ⊔ ρ.fixed)ᶜ = ρ.fixedᶜ := by
      rw [compl_sup, sup_inf_left, sup_compl_eq_top, top_inf_eq]
      exact sup_eq_right.mpr ρ.disjoint.le_compl_right
    simp only [Bool.not_false, Restriction.background]
    rw [this, compl_compl]
  · rfl

/-- The key duality: in a restriction, exactly one of `X` on `s`, `free \ X` on `!s` is accepted. -/
theorem accepts_not {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B} (hX : X ≤ ρ.free) :
    ρ.Accepts h (!s) (ρ.free \ X) ↔ ¬ ρ.Accepts h s X := by
  have key : (ρ.background (!s) ⊔ ρ.free \ X)ᶜ = ρ.background s ⊔ X := by
    rw [bg_not, compl_sup, compl_compl, sdiff_eq, compl_inf, compl_compl]
    have h1 : ρ.background s ≤ ρ.freeᶜ := (disj_bg ρ s).symm.le_compl_right
    rw [inf_sup_left, inf_sup_right, inf_compl_eq_bot, bot_sup_eq, inf_eq_left.mpr h1, inf_comm,
      inf_sup_left, inf_eq_left.mpr hX]
    exact le_antisymm (sup_le le_sup_left (sup_le le_sup_right (inf_le_right.trans le_sup_left)))
      (sup_le le_sup_left (le_sup_left.trans le_sup_right))
  unfold Restriction.Accepts
  rw [signed_not, key]
  simp [hX]

theorem accepts_mono {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} {s : Bool} {X Y : B}
    (hX : ρ.Accepts h s X) (hXY : X ≤ Y) (hY : Y ≤ ρ.free) : ρ.Accepts h s Y :=
  ⟨hY, le_antisymm (Bool.le_true _)
    (hX.2 ▸ signed_mono hm s (sup_le_sup_left hXY _))⟩

/-- Nonpacking inside a restriction. -/
theorem nonpacking {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} {s : Bool} {X Y : B}
    (hX : ρ.Accepts h s X) (hY : ρ.Accepts h (!s) Y) : ¬ Disjoint X Y := by
  intro hd
  refine (accepts_not hX.1).1 (accepts_mono hm hY ?_ sdiff_le) hX
  exact le_sdiff.mpr ⟨hY.1, hd.symm⟩

theorem nonconstant_iff {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} (s : Bool) :
    ρ.Nonconstant h ↔ ρ.Accepts h s ρ.free ∧ ¬ ρ.Accepts h s ⊥ := by
  have key : ρ.Nonconstant h ↔ ρ.Accepts h true ρ.free ∧ ¬ ρ.Accepts h true ⊥ := by
    constructor
    · rintro ⟨⟨X, hX, h1⟩, ⟨Y, hY, h2⟩⟩
      refine ⟨accepts_mono hm (X := X) ⟨hX, h1⟩ hX le_rfl, fun h3 => ?_⟩
      have := (accepts_mono hm h3 bot_le hY).2
      simp only [signed, Restriction.background] at this
      rw [this] at h2; exact absurd h2 (by decide)
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, le_rfl, h1.2⟩, ⊥, bot_le, ?_⟩
      by_contra h3
      exact h2 ⟨bot_le, by simpa [signed, Restriction.background] using h3⟩
  rw [key]
  cases s
  · have a := accepts_not (h := h) (ρ := ρ) (s := true) (X := ⊥) bot_le
    have b := accepts_not (h := h) (ρ := ρ) (s := true) (X := ρ.free) le_rfl
    rw [sdiff_bot] at a
    rw [sdiff_self] at b
    simp only [Bool.not_true] at a b
    rw [a, b, not_not, and_comm]
  · rfl

/-! #### Narrowing -/

theorem narrow_bg_fill (ρ : Restriction B) (Λ : B) (s : Bool) :
    (ρ.narrow Λ s).background s = ρ.background s ⊔ ρ.free \ Λ := by
  cases s
  · simp only [Restriction.background, Restriction.narrow, Bool.false_eq_true, if_false]
    have h1 := ρ.disjoint.le_compl_right
    apply compl_injective
    rw [compl_compl, compl_sup, compl_compl, sdiff_eq, compl_inf, compl_compl, inf_sup_left,
      inf_sup_right, inf_compl_eq_bot, bot_sup_eq, inf_comm (a := ρ.fixed),
      inf_eq_right.mpr ρ.disjoint.symm.le_compl_right]
    rw [inf_sup_right]
    refine le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)
      (sup_le le_sup_right (sup_le le_sup_left (inf_le_left.trans le_sup_right)))
  · simp [Restriction.background, Restriction.narrow]

theorem narrow_bg_empty (ρ : Restriction B) (Λ : B) (s : Bool) :
    (ρ.narrow Λ (!s)).background s = ρ.background s := by
  cases s
  · simp only [Restriction.background, Restriction.narrow, Bool.not_false, if_true]
    congr 1
    rw [sup_left_comm, sup_inf_sdiff, sup_comm]
  · simp [Restriction.background, Restriction.narrow]

theorem narrow_free (ρ : Restriction B) (Λ : B) (b : Bool) : (ρ.narrow Λ b).free = ρ.free ⊓ Λ := rfl

/-- Outside `Λ` filled on the sign `s`. -/
theorem narrow_accepts_fill {h : B → Bool} {ρ : Restriction B} {Λ X : B} {s : Bool}
    (hX : X ≤ ρ.free ⊓ Λ) :
    (ρ.narrow Λ s).Accepts h s X ↔ ρ.Accepts h s (X ⊔ ρ.free \ Λ) := by
  unfold Restriction.Accepts
  rw [narrow_bg_fill, sup_assoc, sup_comm (a := ρ.free \ Λ)]
  simp [narrow_free, hX, hX.trans inf_le_left]

/-- Outside `Λ` empty on the sign `s`. -/
theorem narrow_accepts_empty {h : B → Bool} {ρ : Restriction B} {Λ X : B} {s : Bool}
    (hX : X ≤ ρ.free ⊓ Λ) :
    (ρ.narrow Λ (!s)).Accepts h s X ↔ ρ.Accepts h s X := by
  unfold Restriction.Accepts
  rw [narrow_bg_empty]
  simp only [narrow_free, hX, hX.trans inf_le_left]

/-! #### Releasing fixed coordinates -/

/-- Make all coordinates of `Λ` free, keeping the other fixed values. -/
def release (ρ : Restriction B) (Λ : B) : Restriction B where
  free := Λ
  fixed := ρ.fixed \ Λ
  disjoint := disjoint_sdiff_self_right

theorem release_bg {ρ : Restriction B} {Λ : B} (hΛ : ρ.free ≤ Λ) (s : Bool) :
    (release ρ Λ).background s = ρ.background s \ Λ := by
  cases s
  · simp only [Restriction.background, release]
    rw [sup_sdiff_self_right, sdiff_eq, ← compl_sup]
    congr 1
    rw [sup_comm (a := ρ.free), sup_assoc, sup_eq_right.mpr hΛ, sup_comm]
  · rfl

/-! #### Symmetries -/

/-- The order automorphism `θ` of the inputs preserves the restriction `ρ` of `h`. -/
def Pres (h : B → Bool) (ρ : Restriction B) (θ : B ≃o B) : Prop :=
  θ ρ.free = ρ.free ∧ ∀ X ≤ ρ.free, h (ρ.fixed ⊔ θ X) = h (ρ.fixed ⊔ X)

theorem Pres.le {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {X : B}
    (hX : X ≤ ρ.free) : θ X ≤ ρ.free := hθ.1 ▸ θ.monotone hX

theorem Pres.accepts {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {s : Bool}
    {X : B} (hX : ρ.Accepts h s X) : ρ.Accepts h s (θ X) := by
  cases s
  · have e : ∀ Y ≤ ρ.free, ρ.Accepts h false Y ↔ ¬ ρ.Accepts h true (ρ.free \ Y) := by
      intro Y hY
      have := accepts_not (h := h) (ρ := ρ) (s := true) (X := ρ.free \ Y) sdiff_le
      rwa [sdiff_sdiff_eq_self hY] at this
    rw [e _ (hθ.le hX.1)]
    have h1 := (e _ hX.1).1 hX
    intro h2
    apply h1
    have h3 : ρ.free \ θ X = θ (ρ.free \ X) := by
      conv_lhs => rw [← hθ.1]
      simp [map_sdiff]
    rw [h3] at h2
    refine ⟨sdiff_le, ?_⟩
    have := h2.2
    simp only [signed, Restriction.background] at this ⊢
    rwa [hθ.2 _ sdiff_le] at this
  · refine ⟨hθ.le hX.1, ?_⟩
    have := hX.2
    simp only [signed, Restriction.background] at this ⊢
    rwa [hθ.2 _ hX.1]

/-- A symmetry of `ρ` that fixes `Λ` is a symmetry of `ρ.narrow Λ b`. -/
theorem Pres.narrow {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {Λ : B}
    (hΛ : θ Λ = Λ) (b : Bool) : Pres h (ρ.narrow Λ b) θ := by
  refine ⟨by rw [narrow_free, map_inf, hθ.1, hΛ], fun X hX => ?_⟩
  have hX' : X ≤ ρ.free := hX.trans inf_le_left
  cases b
  · simpa [Restriction.narrow] using hθ.2 X hX'
  · simp only [Restriction.narrow, if_true]
    have h1 : θ (ρ.free \ Λ) = ρ.free \ Λ := by rw [map_sdiff, hθ.1, hΛ]
    have := hθ.2 (ρ.free \ Λ ⊔ X) (sup_le sdiff_le hX')
    rw [map_sup, h1] at this
    simpa [sup_assoc] using this

/-- If `h` itself is invariant under `θ` and `θ` fixes the background, `θ` preserves `ρ`. -/
theorem Pres.of_fixed {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hh : ∀ X, h (θ X) = h X)
    (h1 : θ ρ.free = ρ.free) (h2 : θ ρ.fixed = ρ.fixed) : Pres h ρ θ :=
  ⟨h1, fun X _ => by conv_lhs => rw [← h2, ← map_sup, hh]⟩

/-! #### Minimal and maximal witnesses -/

theorem exists_minterm [Finite B] {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B}
    (hX : ρ.Accepts h s X) : ∃ P ≤ X, ρ.IsMinterm h s P := by
  obtain ⟨P, hP, hm⟩ := (Set.toFinite {Y | ρ.Accepts h s Y}).exists_le_minimal hX
  exact ⟨P, hP, hm⟩

theorem exists_max_neg [Finite B] {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B}
    (hX : X ≤ ρ.free) (hn : ¬ ρ.Accepts h s X) :
    ∃ N, X ≤ N ∧ N ≤ ρ.free ∧ ¬ ρ.Accepts h s N ∧ ρ.IsMinterm h (!s) (ρ.free \ N) := by
  obtain ⟨P, hP, hm⟩ := exists_minterm ((accepts_not hX).2 hn)
  have hPf : P ≤ ρ.free := hm.prop.1
  refine ⟨ρ.free \ P, ?_, sdiff_le, ?_, ?_⟩
  · exact le_sdiff.mpr ⟨hX, (disjoint_sdiff_self_left.mono_left hP).symm⟩
  · rw [← accepts_not (s := s) (X := ρ.free \ P) sdiff_le, sdiff_sdiff_eq_self hPf]
    exact hm.prop
  · rwa [sdiff_sdiff_eq_self hPf]

end BA
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR
section BA2
variable {B : Type} [BooleanAlgebra B]

theorem Pres.symm {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) :
    Pres h ρ θ.symm := by
  have h1 : θ.symm ρ.free = ρ.free := by rw [OrderIso.symm_apply_eq, hθ.1]
  refine ⟨h1, fun X hX => ?_⟩
  have hX' : θ.symm X ≤ ρ.free := h1 ▸ θ.symm.monotone hX
  have := hθ.2 _ hX'
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

theorem Pres.trans {h : B → Bool} {ρ : Restriction B} {θ₁ θ₂ : B ≃o B} (h₁ : Pres h ρ θ₁)
    (h₂ : Pres h ρ θ₂) : Pres h ρ (θ₁.trans θ₂) := by
  refine ⟨by rw [OrderIso.trans_apply, h₁.1, h₂.1], fun X hX => ?_⟩
  rw [OrderIso.trans_apply, h₂.2 _ (h₁.le hX), h₁.2 _ hX]

theorem Pres.accepts_iff {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ)
    {s : Bool} {X : B} : ρ.Accepts h s (θ X) ↔ ρ.Accepts h s X :=
  ⟨fun h => by simpa using hθ.symm.accepts h, fun h => hθ.accepts h⟩

theorem Pres.minterm {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {s : Bool}
    {P : B} (hP : ρ.IsMinterm h s P) : ρ.IsMinterm h s (θ P) := by
  refine ⟨hθ.accepts hP.1, fun Y hY hle => ?_⟩
  have h1 : θ.symm Y ≤ P := by rw [← θ.symm_apply_apply P]; exact θ.symm.monotone hle
  have := hP.2 (hθ.symm.accepts hY) h1
  rw [← θ.apply_symm_apply Y]; exact θ.monotone this

/-- Coordinates for a restriction: transfer between sets of free coordinates and `B`. -/
theorem coord {Ω : Type} {h : B → Bool} {ρ : Restriction B} (em : Set Ω → B)
    (hle : ∀ X, em X ≤ ρ.free) (hiff : ∀ X Y, em X ≤ em Y ↔ X ≤ Y)
    (hsurj : ∀ Y ≤ ρ.free, ∃ X, em X = Y) (hc : ∀ X, em Xᶜ = ρ.free \ em X)
    (F : Set Ω → Bool) (hF : ∀ X, F X = h (ρ.fixed ⊔ em X)) (s : Bool) :
    (∀ X, signed F s X = true ↔ ρ.Accepts h s (em X)) ∧
      ∀ P, ρ.IsMinterm h s (em P) ↔ Minimal (fun X => signed F s X = true) P := by
  have h1 : ∀ X, signed F s X = true ↔ ρ.Accepts h s (em X) := by
    have ht : ∀ X, F X = true ↔ ρ.Accepts h true (em X) := fun X => by
      simp [Restriction.Accepts, hF, hle, signed, Restriction.background]
    intro X
    cases s
    · have h2 := accepts_not (h := h) (s := true) (hle Xᶜ)
      rw [← hc, compl_compl] at h2
      simp only [Bool.not_true] at h2
      rw [h2, ← ht, signed, dual]; simp
    · exact ht X
  refine ⟨h1, fun P => ⟨fun hP => ⟨(h1 _).2 hP.1, fun Y hY hYP => ?_⟩,
    fun hP => ⟨(h1 _).1 hP.1, fun Y hY hYP => ?_⟩⟩⟩
  · exact (hiff _ _).1 (hP.2 ((h1 _).1 hY) ((hiff _ _).2 hYP))
  · obtain ⟨Y, rfl⟩ := hsurj Y hY.1
    exact (hiff _ _).2 (hP.2 ((h1 _).2 hY) ((hiff _ _).1 hYP))

end BA2

section Perm
variable {V : Type} [DecidableEq V]

/-- Extend a partial injection inside a finite set `S` to a permutation moving only `S`. -/
theorem exists_perm {S A : Finset V} (hA : A ⊆ S) (g : V → V) (hg : ∀ a ∈ A, g a ∈ S)
    (hinj : Set.InjOn g A) : ∃ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) ∧ ∀ a ∈ A, σ a = g a := by
  classical
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := S) (t := S)
    (by simp) (s := A.subtype (· ∈ S)) (f := fun x => g x)
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hg _ (by simpa using hx))
    (by intro x hx y hy hxy
        exact Subtype.ext (hinj (by simpa using hx) (by simpa using hy) hxy))
  refine ⟨Equiv.Perm.ofSubtype e, fun v hv => Equiv.Perm.ofSubtype_apply_of_not_mem _ hv, ?_⟩
  intro a ha
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hA ha)]
  exact he ⟨a, hA ha⟩ (by simpa using ha)

/-- Move a set `A ⊆ S` into a set `T ⊆ S` that is at least as large. -/
theorem exists_perm_into {S A T : Finset V} (hA : A ⊆ S) (hT : T ⊆ S) (h : A.card ≤ T.card) :
    ∃ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) ∧ ∀ a ∈ A, σ a ∈ T := by
  classical
  obtain ⟨T', hT', hc⟩ := Finset.exists_subset_card_eq h
  let e := Finset.equivOfCardEq hc.symm
  obtain ⟨σ, h1, h2⟩ := exists_perm hA (fun v => if hv : v ∈ A then (e ⟨v, hv⟩ : V) else v)
    (fun a ha => by simp only [ha, dif_pos]; exact hT (hT' (e ⟨a, ha⟩).2))
    (fun a ha b hb hab => by
      have ha' : a ∈ A := ha
      have hb' : b ∈ A := hb
      simp only [ha', hb', dif_pos] at hab
      simpa using e.injective (Subtype.ext hab))
  exact ⟨σ, h1, fun a ha => by rw [h2 a ha]; simp only [ha, dif_pos]; exact hT' (e ⟨a, ha⟩).2⟩

end Perm
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR QAlgorithms
open scoped ENNReal

section Trees
variable {Ω Ω' : Type}

/-- Simulate a tree: coordinate `e` is either a constant or read off one coordinate of the new
input, possibly negated; the output is post-composed with `o`. -/
def simTree (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) :
    DecisionTree Ω Bool Bool → DecisionTree Ω' Bool Bool
  | .leaf a => .leaf (o a)
  | .node i next => match q i with
    | .inl c => simTree q o (next c)
    | .inr (j, b) => .node j fun x => simTree q o (next (xor b x))

theorem simTree_eval (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) (x : Ω → Bool) (y : Ω' → Bool)
    (hxy : ∀ e, x e = Sum.elim id (fun jb => xor jb.2 (y jb.1)) (q e))
    (t : DecisionTree Ω Bool Bool) : (simTree q o t).eval y = o (t.eval x) := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    have h := hxy i
    unfold simTree
    cases hq : q i with
    | inl c => rw [hq] at h; simp only [Sum.elim_inl, id] at h; simp [DecisionTree.eval, ih, h]
    | inr jb => rw [hq] at h; simp only [Sum.elim_inr] at h; simp [DecisionTree.eval, ih, h]

theorem simTree_queries (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) (x : Ω → Bool)
    (y : Ω' → Bool) (hxy : ∀ e, x e = Sum.elim id (fun jb => xor jb.2 (y jb.1)) (q e))
    (t : DecisionTree Ω Bool Bool) : (simTree q o t).queries y ≤ t.queries x := by
  induction t with
  | leaf a => simp [simTree, DecisionTree.queries]
  | node i next ih =>
    have h := hxy i
    unfold simTree
    cases hq : q i with
    | inl c =>
      rw [hq] at h; simp only [Sum.elim_inl, id] at h
      simp only [DecisionTree.queries, h]; exact (ih c).trans (Nat.le_add_left _ _)
    | inr jb =>
      rw [hq] at h; simp only [Sum.elim_inr] at h
      simp only [DecisionTree.queries, h]; exact Nat.add_le_add_left (ih _) 1

/-- A tree querying a whole finite set of coordinates and then answering `F`. -/
theorem exists_full_tree [Finite Ω] (h : Set Ω → Bool) :
    ∃ t : DecisionTree Ω Bool Bool, (∀ X, t.eval (bits X) = h X) ∧ ∃ N, t.MakesAtMost N := by
  classical
  have := Fintype.ofFinite Ω
  have key : ∀ A : Finset Ω, ∀ F : (Ω → Bool) → Bool,
      (∀ x y, (∀ e ∈ A, x e = y e) → F x = F y) →
      ∃ t : DecisionTree Ω Bool Bool, (∀ x, t.eval x = F x) ∧ t.MakesAtMost A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro F hF
      exact ⟨.leaf (F fun _ => false), fun x => hF _ _ (by simp), fun x => by
        simp [DecisionTree.queries]⟩
    | insert a A ha ih =>
      intro F hF
      have h1 : ∀ b : Bool, ∃ t : DecisionTree Ω Bool Bool,
          (∀ x, t.eval x = F (Function.update x a b)) ∧ t.MakesAtMost A.card := by
        intro b
        apply ih
        intro x y hxy
        apply hF
        intro e he
        by_cases hea : e = a
        · subst hea; simp
        · rw [Function.update_of_ne hea, Function.update_of_ne hea]
          exact hxy e ((Finset.mem_insert.mp he).resolve_left hea)
      choose t ht hq using h1
      refine ⟨.node a t, fun x => ?_, fun x => ?_⟩
      · simp [DecisionTree.eval, ht]
      · rw [Finset.card_insert_of_notMem ha, DecisionTree.queries]
        have := hq (x a) x; omega
  obtain ⟨t, h1, h2⟩ := key Finset.univ (fun x => h {e | x e = true}) (by
    intro x y hxy
    congr 1; ext e; simp [hxy e (Finset.mem_univ e)])
  refine ⟨t, fun X => ?_, _, h2⟩
  rw [h1]; congr 1; ext e; simp [bits]

end Trees

section Prob
variable {Ω Ω' : Type}

/-- Real-valued probability of a set of trees. -/
noncomputable def pr (A : RandDecisionTree Ω Bool Bool) (E : Set (DecisionTree Ω Bool Bool)) : ℝ :=
  (A.toOuterMeasure E).toReal

theorem pr_ne_top (A : RandDecisionTree Ω Bool Bool) (E) : A.toOuterMeasure E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc A.toOuterMeasure E ≤ A.toOuterMeasure Set.univ := A.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff A _).2 (Set.subset_univ _))

theorem pr_mono {A : RandDecisionTree Ω Bool Bool} {E F : Set _} (h : E ∩ A.support ⊆ F) :
    pr A E ≤ pr A F :=
  ENNReal.toReal_mono (pr_ne_top _ _) (PMF.toOuterMeasure_mono A h)

theorem pr_nonneg (A : RandDecisionTree Ω Bool Bool) (E) : 0 ≤ pr A E := ENNReal.toReal_nonneg

theorem pr_union_le (A : RandDecisionTree Ω Bool Bool) (E F) : pr A (E ∪ F) ≤ pr A E + pr A F := by
  unfold pr
  rw [← ENNReal.toReal_add (pr_ne_top _ _) (pr_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨pr_ne_top _ _, pr_ne_top _ _⟩)
    (MeasureTheory.measure_union_le _ _)

theorem pr_univ (A : RandDecisionTree Ω Bool Bool) : pr A Set.univ = 1 := by
  unfold pr
  rw [(PMF.toOuterMeasure_apply_eq_one_iff A _).2 (Set.subset_univ _)]; rfl

theorem pr_le_one (A : RandDecisionTree Ω Bool Bool) (E) : pr A E ≤ 1 :=
  (pr_mono (Set.subset_univ _)).trans (pr_univ A).le

theorem successProb_eq (A : RandDecisionTree Ω Bool Bool) (x : Ω → Bool) (a : Bool) :
    successProb A x a = pr A {t | t.eval x = a} := by
  unfold successProb pr
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem queryProb_eq (A : RandDecisionTree Ω Bool Bool) (X : Set Ω) (e : Ω) :
    queryProb A X e = pr A {t | e ∈ queriedSet t (bits X)} := rfl

/-- Expected counts: if every tree in the support lies in at most `N` of the sets `E i`, the
probabilities sum to at most `N`. -/
theorem sum_pr_le {ι : Type*} (A : RandDecisionTree Ω Bool Bool) (I : Finset ι)
    (E : ι → Set (DecisionTree Ω Bool Bool)) (N : ℝ) (hN : 0 ≤ N)
    (h : ∀ t ∈ A.support, (({i ∈ (I : Set ι) | t ∈ E i}.ncard : ℕ) : ℝ) ≤ N) :
    ∑ i ∈ I, pr A (E i) ≤ N := by
  classical
  have h1 : ∑ i ∈ I, A.toOuterMeasure (E i) ≤ ENNReal.ofReal N := by
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    calc ∑' t, ∑ i ∈ I, (E i).indicator A t ≤ ∑' t, A t * ENNReal.ofReal N := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          by_cases ht : t ∈ A.support
          · have e : ∑ i ∈ I, (E i).indicator A t = A t * (({i ∈ (I : Set ι) | t ∈ E i}.ncard : ℕ) : ℝ≥0∞) := by
              have : {i ∈ (I : Set ι) | t ∈ E i} = ((I.filter fun i => t ∈ E i : Finset ι) : Set ι) := by
                ext; simp
              rw [this, Set.ncard_coe_finset, Finset.card_filter]
              push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : t ∈ E i <;> simp [hi]
            rw [e]
            refine mul_le_mul_right ?_ _
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (h t ht)
          · have h0 : A t = 0 := by simpa using ht
            simp [Set.indicator, h0]
      _ = ENNReal.ofReal N := by rw [ENNReal.tsum_mul_right, A.tsum_coe, one_mul]
  unfold pr
  rw [← ENNReal.toReal_sum (fun i _ => pr_ne_top _ _)]
  exact ENNReal.toReal_le_of_le_ofReal hN h1

theorem queried_ncard (t : DecisionTree Ω Bool Bool) (x : Ω → Bool) :
    (queriedSet t x).Finite ∧ (queriedSet t x).ncard ≤ t.queries x := by
  induction t with
  | leaf a => simp [queriedSet]
  | node i next ih =>
    refine ⟨(ih (x i)).1.insert _, ?_⟩
    simp only [queriedSet, DecisionTree.queries]
    have := Set.ncard_insert_le i (queriedSet (next (x i)) x)
    have := (ih (x i)).2
    omega

/-- If two inputs agree on the coordinates queried on the first, the runs agree. -/
theorem eval_congr (t : DecisionTree Ω Bool Bool) (x y : Ω → Bool)
    (h : ∀ e ∈ queriedSet t x, x e = y e) : t.eval x = t.eval y := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    have h1 : x i = y i := h i (Set.mem_insert _ _)
    simp only [DecisionTree.eval]
    rw [← h1]
    exact ih _ fun e he => h e (Set.mem_insert_of_mem _ he)

/-- If the run on `x` meets a coordinate where `x`, `y` differ, then one of the two runs meets a
coordinate that is `0` on its own input and `1` on the other. -/
theorem first_diff (t : DecisionTree Ω Bool Bool) (x y : Ω → Bool)
    (h : ∃ e ∈ queriedSet t x, x e ≠ y e) :
    (∃ e ∈ queriedSet t x, x e = false ∧ y e = true) ∨
      ∃ e ∈ queriedSet t y, y e = false ∧ x e = true := by
  induction t with
  | leaf a => simp [queriedSet] at h
  | node i next ih =>
    by_cases h1 : x i = y i
    · obtain ⟨e, he, hne⟩ := h
      rcases he with rfl | he
      · exact absurd h1 hne
      rcases ih (x i) ⟨e, he, hne⟩ with ⟨e', h2, h3⟩ | ⟨e', h2, h3⟩
      · exact Or.inl ⟨e', Set.mem_insert_of_mem _ h2, h3⟩
      · exact Or.inr ⟨e', Set.mem_insert_of_mem _ (h1 ▸ h2), h3⟩
    · cases hx : x i <;> cases hy : y i
      · exact absurd (hx.trans hy.symm) h1
      · exact Or.inl ⟨i, Set.mem_insert _ _, hx, hy⟩
      · exact Or.inr ⟨i, Set.mem_insert _ _, hy, hx⟩
      · exact absurd (hx.trans hy.symm) h1

theorem bits_eq_true {X : Set Ω} {e : Ω} : bits X e = true ↔ e ∈ X := by simp [bits]
theorem bits_eq_false {X : Set Ω} {e : Ω} : bits X e = false ↔ e ∉ X := by simp [bits]

/-- `R` is attained. -/
theorem exists_alg [Finite Ω] (h : Set Ω → Bool) : ∃ A, ComputesWithin A h (R h) := by
  have hne : {t : ℕ | ∃ A : RandDecisionTree Ω Bool Bool, ComputesWithin A h t}.Nonempty := by
    obtain ⟨t, h1, N, h2⟩ := exists_full_tree h
    refine ⟨N, PMF.pure t, ?_, fun X => ?_⟩
    · intro t' ht'
      rw [PMF.support_pure, Set.mem_singleton_iff] at ht'
      exact ht' ▸ h2
    · rw [successProb, PMF.pure_map, h1, PMF.pure_apply_self]; norm_num
  exact Nat.sInf_mem hne

theorem exists_alg_le [Finite Ω] (h : Set Ω → Bool) {t : ℕ} (ht : R h ≤ t) :
    ∃ A, ComputesWithin A h t := by
  obtain ⟨A, h1, h2⟩ := exists_alg h
  exact ⟨A, fun T hT x => (h1 T hT x).trans ht, h2⟩

theorem R_le {h : Set Ω → Bool} {t : ℕ} {A} (hA : ComputesWithin A h t) : R h ≤ t :=
  Nat.sInf_le ⟨A, hA⟩

/-- General simulation inequality. -/
theorem R_sim [Finite Ω] (h : Set Ω → Bool) (h' : Set Ω' → Bool) (φ : Set Ω' → Set Ω)
    (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool)
    (hq : ∀ Y e, bits (φ Y) e = Sum.elim id (fun jb => xor jb.2 (bits Y jb.1)) (q e))
    (ho : Function.Injective o) (hh : ∀ Y, h' Y = o (h (φ Y))) : R h' ≤ R h := by
  obtain ⟨A, h1, h2⟩ := exists_alg h
  refine R_le (A := A.map (simTree q o)) ⟨?_, fun Y => ?_⟩
  · intro t ht y
    rw [PMF.support_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    refine (simTree_queries q o (bits (φ {e | y e = true})) y ?_ t).trans (h1 t ht _)
    intro e; rw [hq]
    congr 1; funext jb; congr 1
    simp [bits]
  · refine (h2 (φ Y)).trans ?_
    rw [successProb_eq, successProb]
    rw [PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    refine pr_mono fun t ht => ?_
    have := ht.1
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp, Set.mem_singleton_iff] at this ⊢
    rw [simTree_eval q o _ _ (hq Y), this, hh]

theorem R_restrict [Finite Ω] (h : Set Ω → Bool) (Λ Γ : Set Ω) (hd : Disjoint Λ Γ) :
    R (restrictFn h Λ Γ) ≤ R h := by
  classical
  refine R_sim h _ (fun Y => Γ ∪ Subtype.val '' Y)
    (fun e => if he : e ∈ Λ then .inr (⟨e, he⟩, false) else .inl (decide (e ∈ Γ))) id ?_
    Function.injective_id fun Y => rfl
  intro Y e
  by_cases he : e ∈ Λ
  · have hg : e ∉ Γ := fun hg => Set.disjoint_left.mp hd he hg
    simp [he, bits, hg]
  · simp [he, bits]

theorem R_compl_out [Finite Ω] (h : Set Ω → Bool) : R (fun X => !h X) ≤ R h :=
  R_sim h _ id (fun e => .inr (e, false)) not (by simp) Bool.not_injective fun _ => rfl

theorem R_dual_le [Finite Ω] (h : Set Ω → Bool) : R (dual h) ≤ R h :=
  R_sim h _ compl (fun e => .inr (e, true)) not (by intro Y e; by_cases he : e ∈ Y <;> simp [bits, he])
    Bool.not_injective fun _ => rfl

theorem dual_dual {B : Type} [BooleanAlgebra B] (h : B → Bool) : dual (dual h) = h := by
  funext X; simp [dual]

theorem R_dual [Finite Ω] (h : Set Ω → Bool) : R (dual h) = R h :=
  le_antisymm (R_dual_le h) (by simpa [dual_dual] using R_dual_le (dual h))

theorem R_relabel_le [Finite Ω] (h : Set Ω → Bool) (e : Ω ≃ Ω') :
    R (fun X : Set Ω' => h (e ⁻¹' X)) ≤ R h :=
  R_sim h _ (fun Y => e ⁻¹' Y) (fun x => .inr (e x, false)) id
    (by intro Y x; by_cases he : e x ∈ Y <;> simp [bits, he]) Function.injective_id fun _ => rfl

theorem R_relabel [Finite Ω] (h : Set Ω → Bool) (e : Ω ≃ Ω') :
    R (fun X : Set Ω' => h (e ⁻¹' X)) = R h := by
  refine le_antisymm (R_relabel_le h e) ?_
  have : Finite Ω' := Finite.of_equiv Ω e
  have := R_relabel_le (fun X : Set Ω' => h (e ⁻¹' X)) e.symm
  refine le_of_eq_of_le ?_ this
  congr 1; funext X; congr 1; ext x; simp

/-- A nonconstant function needs at least one query. -/
theorem one_le_R [Finite Ω] (h : Set Ω → Bool) (hn : IsNontrivial h) : 1 ≤ R h := by
  by_contra h0
  have h0 : R h = 0 := by omega
  obtain ⟨A, h1, h2⟩ := exists_alg h
  rw [h0] at h1
  obtain ⟨⟨X, hX⟩, Y, hY⟩ := hn
  have a := h2 X
  have b := h2 Y
  rw [successProb_eq, hX] at a
  rw [successProb_eq, hY] at b
  have hle : pr A {t | t.eval (bits X) = true} + pr A {t | t.eval (bits Y) = false} ≤ 1 := by
    have e : ∀ t ∈ A.support, t.eval (bits X) = t.eval (bits Y) := by
      intro t ht
      apply eval_congr
      have hq := queried_ncard t (bits X)
      have := (hq.2.trans (h1 t ht (bits X)))
      rw [Nat.le_zero, Set.ncard_eq_zero hq.1] at this
      simp [this]
    have := sum_pr_le A (Finset.univ : Finset Bool) (fun b => {t | t.eval (bits X) = b}) 1 zero_le_one ?_
    · rw [Fintype.sum_bool] at this
      refine le_trans ?_ this
      gcongr
      refine pr_mono fun t ht => ?_
      simp only [Set.mem_ofPred_eq]; rw [e t ht.2]; exact ht.1
    · intro t _
      have : {i ∈ ((Finset.univ : Finset Bool) : Set Bool) | t ∈ {t | t.eval (bits X) = i}} = {t.eval (bits X)} := by
        ext i; simp [eq_comm]
      rw [this]; simp
  linarith

/-- Lemma 5, first part. -/
theorem queryProb_ge {h : Set Ω → Bool} {t : ℕ} {P : Set Ω}
    (hP : Minimal (fun X => h X = true) P) {A : RandDecisionTree Ω Bool Bool}
    (hA : ComputesWithin A h t) {e : Ω} (he : e ∈ P) : 1 / 3 ≤ queryProb A P e := by
  have h1 := hA.2 P
  have h2 := hA.2 (P \ {e})
  have h3 : h (P \ {e}) = false := by
    by_contra hc
    have := hP.le_of_le (y := P \ {e}) (by simpa using hc) Set.sdiff_subset he
    exact this.2 rfl
  rw [successProb_eq, hP.prop] at h1
  rw [successProb_eq, h3] at h2
  rw [queryProb_eq]
  have h4 : 1 ≤ pr A {t | e ∈ queriedSet t (bits P)} + pr A {t | t.eval (bits P) = t.eval (bits (P \ {e}))} := by
    rw [← pr_univ A]
    refine le_trans (pr_mono ?_) (pr_union_le _ _ _)
    rintro t -
    by_cases hq : e ∈ queriedSet t (bits P)
    · exact Or.inl hq
    · right
      apply eval_congr
      intro e' he'
      have hne : e' ≠ e := fun h => hq (h ▸ he')
      by_cases hm : e' ∈ P <;> simp [bits, hm, hne]
  have h5 := sum_pr_le A (Finset.univ : Finset (Fin 3)) ![{t | t.eval (bits P) = true},
    {t | t.eval (bits (P \ {e})) = false}, {t | t.eval (bits P) = t.eval (bits (P \ {e}))}] 2
    (by norm_num) ?_
  · simp [Fin.sum_univ_three] at h5
    linarith
  · intro t _
    have : {i ∈ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) | t ∈ (![{t | t.eval (bits P) = true},
      {t | t.eval (bits (P \ {e})) = false}, {t | t.eval (bits P) = t.eval (bits (P \ {e}))}] :
      Fin 3 → Set (DecisionTree Ω Bool Bool)) i} ≠ Set.univ := by
      intro hu
      have a0 : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      have a1 : (1 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      have a2 : (2 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      rw [← hu] at a0 a1 a2
      have b0 := a0.2; have b1 := a1.2; have b2 := a2.2
      change t.eval (bits P) = true at b0
      change t.eval (bits (P \ {e})) = false at b1
      change t.eval (bits P) = t.eval (bits (P \ {e})) at b2
      rw [b0, b1] at b2; exact absurd b2 (by decide)
    have h6 := Set.ncard_lt_card this
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h6
    exact_mod_cast Nat.lt_succ_iff.mp h6

theorem minterm_card [Finite Ω] {h : Set Ω → Bool} {t : ℕ} (ht : R h ≤ t) {P : Set Ω}
    (hP : Minimal (fun X => h X = true) P) : P.ncard ≤ 3 * t := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨A, hA⟩ := exists_alg_le h ht
  have h1 := sum_pr_le A P.toFinset (fun e => {t | e ∈ queriedSet t (bits P)}) t (by positivity) ?_
  · have h2 : ∑ e ∈ P.toFinset, (1 / 3 : ℝ) ≤ t :=
      (Finset.sum_le_sum fun e he => queryProb_ge hP hA (by simpa using he)).trans h1
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at h2
    have : (P.ncard : ℝ) ≤ 3 * t := by linarith
    exact_mod_cast this
  · intro T hT
    have hq := queried_ncard T (bits P)
    exact_mod_cast ((Set.ncard_le_ncard (s := {i | i ∈ (↑P.toFinset : Set Ω) ∧ T ∈ {t | i ∈ queriedSet t (bits P)}}) (fun e he => he.2) hq.1).trans hq.2).trans (hA.1 T hT _)

/-- **Abstract swap bound.** `Q i`, `i ∈ ι`, are minterms of `h`; for every pair `j ∈ J`,
`act j` permutes the indices. If for every `i` at least `m` pairs `j` come with a coordinate of
`Q i` that is missing from `Q (act j i)`, and every coordinate missing from `Q i` belongs to
`Q (act j i)` for at most `D` pairs `j`, then `m ≤ 6 D t`. -/
theorem swap_abstract [Finite Ω] {h : Set Ω → Bool} {t : ℕ} (ht : R h ≤ t)
    {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] (Q : ι → Set Ω)
    (hQ : ∀ i, Minimal (fun X => h X = true) (Q i)) (act : J → ι → ι)
    (hact : ∀ j i, act j (act j i) = i) (m D : ℝ)
    (hD : 0 ≤ D) (hlow : ∀ i, ∃ T : Finset J, m ≤ T.card ∧ ∀ j ∈ T, ∃ e ∈ Q i, e ∉ Q (act j i))
    (hup : ∀ i, ∀ e ∉ Q i, (({j | e ∈ Q (act j i)}.ncard : ℕ) : ℝ) ≤ D) :
    m ≤ 6 * D * t := by
  classical
  obtain ⟨A, hA⟩ := exists_alg_le h ht
  let Z : ι → ι → Set (DecisionTree Ω Bool Bool) := fun i i' =>
    {T | ∃ e ∈ queriedSet T (bits (Q i)), bits (Q i) e = false ∧ bits (Q i') e = true}
  let Y : ι → ι → Set (DecisionTree Ω Bool Bool) := fun i i' =>
    {T | ∃ e ∈ queriedSet T (bits (Q i)), bits (Q i) e ≠ bits (Q i') e}
  have hYZ : ∀ i i', pr A (Y i i') ≤ pr A (Z i i') + pr A (Z i' i) := fun i i' =>
    (pr_mono fun T hT => by
      rcases first_diff T _ _ hT.1 with h | h
      · exact Or.inl h
      · exact Or.inr h).trans (pr_union_le _ _ _)
  have lower : ∀ i, m / 3 ≤ ∑ j, pr A (Y i (act j i)) := by
    intro i
    obtain ⟨T, hT, hj⟩ := hlow i
    calc m / 3 ≤ ∑ j ∈ T, (1 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; linarith
      _ ≤ ∑ j ∈ T, pr A (Y i (act j i)) := by
          refine Finset.sum_le_sum fun j hjT => ?_
          obtain ⟨e, he, he'⟩ := hj j hjT
          refine (queryProb_ge (hQ i) hA he).trans (pr_mono fun T hT => ⟨e, hT.1, ?_⟩)
          rw [bits_eq_true.2 he, bits_eq_false.2 he']; decide
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun j => pr_nonneg _ _
  have upper : ∀ i, ∑ j, pr A (Z i (act j i)) ≤ D * t := by
    intro i
    refine sum_pr_le A Finset.univ (fun j => Z i (act j i)) (D * t) (by positivity) fun T hT => ?_
    have hq := queried_ncard T (bits (Q i))
    have hqt := hq.2.trans (hA.1 T hT _)
    let q : Finset Ω := (hq.1.subset (t := queriedSet T (bits (Q i)) \ Q i) Set.sdiff_subset).toFinset
    have hsub : {j ∈ ((Finset.univ : Finset J) : Set J) | T ∈ Z i (act j i)} ⊆
        ((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i) : Finset J) : Set J) := by
      rintro j ⟨-, e, he, h1, h2⟩
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨e, by simpa [q] using ⟨he, bits_eq_false.1 h1⟩, bits_eq_true.1 h2⟩
    have h1 := (Set.ncard_le_ncard hsub (Finset.finite_toSet _))
    rw [Set.ncard_coe_finset] at h1
    have h2 : ((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i)).card : ℝ) ≤ q.card * D := by
      refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
      push_cast
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun e he => ?_
      have he' : e ∉ Q i := by
        have : e ∈ queriedSet T (bits (Q i)) \ Q i := by simpa [q] using he
        exact this.2
      have := hup i e he'
      rwa [show {j | e ∈ Q (act j i)} = ((Finset.univ.filter fun j => e ∈ Q (act j i) : Finset J) : Set J) by
        ext; simp, Set.ncard_coe_finset] at this
    have h3 : (q.card : ℝ) ≤ t := by
      have : q.card ≤ (queriedSet T (bits (Q i))).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (by simp [q]) hq.1
      exact_mod_cast this.trans hqt
    calc _ ≤ (((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ q.card * D := h2
      _ ≤ D * t := by rw [mul_comm]; gcongr
  have flip : ∑ i, ∑ j, pr A (Z (act j i) i) = ∑ i, ∑ j, pr A (Z i (act j i)) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => pr A (Z i (act j i)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (⟨act j, act j, hact j, hact j⟩ : ι ≃ ι) _ _ fun i => ?_
    simp only [Equiv.coe_fn_mk, hact]
  have tot : ∑ _i : ι, m / 3 ≤ ∑ _i : ι, 2 * (D * t) := by
    calc _ ≤ ∑ i, ∑ j, pr A (Y i (act j i)) := Finset.sum_le_sum fun i _ => lower i
      _ ≤ ∑ i, ∑ j, (pr A (Z i (act j i)) + pr A (Z (act j i) i)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hYZ _ _
      _ = 2 * ∑ i, ∑ j, pr A (Z i (act j i)) := by
          simp only [Finset.sum_add_distrib]; rw [flip]; ring
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr with i _; exact upper i
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at tot
  have hc : (0 : ℝ) < (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_pos.2 Finset.univ_nonempty
  have := le_of_mul_le_mul_left tot hc
  linarith

/-- Stop after `k` queries, answering `false`. -/
def trunc : ℕ → DecisionTree Ω Bool Bool → DecisionTree Ω Bool Bool
  | _, .leaf a => .leaf a
  | 0, .node _ _ => .leaf false
  | k + 1, .node i next => .node i fun b => trunc k (next b)

theorem trunc_queries (t : DecisionTree Ω Bool Bool) (k : ℕ) (x : Ω → Bool) :
    (trunc k t).queries x ≤ k := by
  induction t generalizing k with
  | leaf a => cases k <;> simp [trunc, DecisionTree.queries]
  | node i next ih =>
    cases k with
    | zero => simp [trunc, DecisionTree.queries]
    | succ k => simp only [trunc, DecisionTree.queries]; have := ih (x i) k; omega

theorem trunc_eval (t : DecisionTree Ω Bool Bool) (k : ℕ) (x : Ω → Bool) (h : t.queries x ≤ k) :
    (trunc k t).eval x = t.eval x := by
  induction t generalizing k with
  | leaf a => cases k <;> simp [trunc]
  | node i next ih =>
    cases k with
    | zero => simp [DecisionTree.queries] at h
    | succ k =>
      simp only [trunc, DecisionTree.eval]
      simp only [DecisionTree.queries] at h
      exact ih _ _ (by omega)

theorem R_le_of_zeroError (h : Set Ω → Bool) (A : RandDecisionTree Ω Bool Bool)
    (hA : IsZeroError A h) : (R h : ℝ≥0∞) ≤ 3 * ⨆ X : Set Ω, expectedQueries A X := by
  set T := ⨆ X : Set Ω, expectedQueries A X with hT
  by_cases htop : T = ∞
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  have h3 : 3 * T ≠ ∞ := ENNReal.mul_ne_top (by norm_num) htop
  set K := ⌊(3 * T).toReal⌋₊ with hK
  have hKle : (K : ℝ≥0∞) ≤ 3 * T := by
    rw [← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
  have hlt : T.toReal * 3 < K + 1 := by
    have := Nat.lt_floor_add_one (3 * T).toReal
    rw [ENNReal.toReal_mul] at this
    simp only [ENNReal.toReal_ofNat] at this
    rw [ENNReal.toReal_mul] at hK
    simp only [ENNReal.toReal_ofNat] at hK
    rw [hK]; linarith
  refine le_trans ?_ hKle
  rw [Nat.cast_le]
  refine R_le (A := A.map (trunc K)) ⟨?_, fun X => ?_⟩
  · intro t ht x
    rw [PMF.support_map] at ht
    obtain ⟨t, -, rfl⟩ := ht
    exact trunc_queries t K x
  · rw [successProb, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    change 2 / 3 ≤ pr A _
    have h1 : 1 ≤ pr A (((fun t => t.eval (bits X)) ∘ trunc K) ⁻¹' {h X}) +
        pr A {t | K + 1 ≤ t.queries (bits X)} := by
      rw [← pr_univ A]
      refine le_trans (pr_mono fun t ht => ?_) (pr_union_le _ _ _)
      by_cases hq : K + 1 ≤ t.queries (bits X)
      · exact Or.inr hq
      · left
        simp only [Set.mem_preimage, Function.comp, Set.mem_singleton_iff]
        rw [trunc_eval _ _ _ (by omega)]
        exact hA t ht.2 X
    have h2 : ((K + 1 : ℕ) : ℝ≥0∞) * A.toOuterMeasure {t | K + 1 ≤ t.queries (bits X)} ≤ T := by
      refine le_trans ?_ (le_iSup (fun X => expectedQueries A X) X)
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, expectedQueries]
      refine ENNReal.tsum_le_tsum fun t => ?_
      by_cases ht : K + 1 ≤ t.queries (bits X)
      · rw [Set.indicator_of_mem (by exact ht), mul_comm]
        gcongr
      · rw [Set.indicator_of_notMem (by exact ht)]; simp
    have h4 : ((K : ℝ) + 1) * pr A {t | K + 1 ≤ t.queries (bits X)} ≤ T.toReal := by
      have := ENNReal.toReal_mono htop h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
      push_cast at this
      exact this
    have hp := pr_nonneg A {t | K + 1 ≤ t.queries (bits X)}
    have h5 : pr A {t | K + 1 ≤ t.queries (bits X)} ≤ 1 / 3 := by
      by_contra hc
      push Not at hc
      have : ((K : ℝ) + 1) * (1 / 3) < ((K : ℝ) + 1) * pr A {t | K + 1 ≤ t.queries (bits X)} := by
        gcongr
      linarith
    linarith

/-- `R_{1/3} ≤ 3 R_0`. -/
theorem R_le_three_R0 (h : Set Ω → Bool) : (R h : ℝ≥0∞) ≤ 3 * R0 h := by
  by_contra hc
  push Not at hc
  rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hc
  simp only [R0, iInf_lt_iff] at hc
  obtain ⟨A, hA, hlt⟩ := hc
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm] at hlt
  exact absurd (R_le_of_zeroError h A hA) (not_le.mpr hlt)

end Prob
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR QAlgorithms

section
variable {V : Type}

/-- Relabelling as an order automorphism. -/
def gmap (σ : Equiv.Perm V) : SimpleGraph V ≃o SimpleGraph V where
  toFun G := G.map σ
  invFun G := G.map σ.symm
  left_inv G := by
    change (G.map σ).map σ.symm = G
    rw [SimpleGraph.map_map]; simp
  right_inv G := by
    change (G.map σ.symm).map σ = G
    rw [SimpleGraph.map_map]; simp
  map_rel_iff' := by
    intro G H
    constructor
    · intro h u v huv
      have := h (show (G.map σ).Adj (σ u) (σ v) from
        (SimpleGraph.map_adj_apply (f := σ.toEmbedding)).2 huv)
      exact (SimpleGraph.map_adj_apply (f := σ.toEmbedding)).1 this
    · intro h
      exact SimpleGraph.map_monotone σ.toEmbedding h

theorem gmap_apply (σ : Equiv.Perm V) (G : SimpleGraph V) : gmap σ G = G.map σ := rfl

theorem gmap_adj (σ : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (gmap σ G).Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) := by
  rw [gmap_apply]
  have := SimpleGraph.map_adj_apply (f := σ.toEmbedding) (G := G) (a := σ.symm u) (b := σ.symm v)
  simpa using this

theorem gmap_adj' (σ : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (gmap σ G).Adj (σ u) (σ v) ↔ G.Adj u v := by simp [gmap_adj]

theorem gmap_trans (σ τ : Equiv.Perm V) (G : SimpleGraph V) :
    gmap τ (gmap σ G) = gmap (τ * σ) G := by
  ext u v; simp only [gmap_adj]; rfl

theorem inter_iff {f : SimpleGraph V → Bool} {ρ : Restriction (SimpleGraph V)} {S : Finset V} :
    Interchangeable f ρ S ↔ ∀ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) → Pres f ρ (gmap σ) :=
  Iff.rfl

theorem Interchangeable.mono' {f : SimpleGraph V → Bool} {ρ : Restriction (SimpleGraph V)}
    {S T : Finset V} (h : Interchangeable f ρ S) (hT : T ⊆ S) : Interchangeable f ρ T :=
  fun σ hσ => h σ fun v hv => hσ v fun hv' => hv (hT hv')

theorem isGraphProperty_gmap {f : SimpleGraph V → Bool} (hf : IsGraphProperty f)
    (σ : Equiv.Perm V) (G : SimpleGraph V) : f (gmap σ G) = f G :=
  (hf _ _ ⟨SimpleGraph.Iso.map σ G⟩).symm

/-! Free pairs as coordinates -/

/-- The graph with edge set `X`. -/
def gem (Λ : SimpleGraph V) (X : Set Λ.edgeSet) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' X)

theorem gem_adj {Λ : SimpleGraph V} {X : Set Λ.edgeSet} {u v : V} :
    (gem Λ X).Adj u v ↔ ∃ h : s(u, v) ∈ Λ.edgeSet, (⟨s(u, v), h⟩ : Λ.edgeSet) ∈ X := by
  unfold gem
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨e, he⟩, h1, h2⟩, -⟩
    simp only at h2; subst h2; exact ⟨he, h1⟩
  · rintro ⟨h, hX⟩
    exact ⟨⟨_, hX, rfl⟩, (Λ.mem_edgeSet.1 h).ne⟩

theorem gcoord {f : SimpleGraph V → Bool} {ρ : Restriction (SimpleGraph V)} (s : Bool) :
    (∀ X, signed (graphRestrictFn f ρ) s X = true ↔ ρ.Accepts f s (gem ρ.free X)) ∧
      ∀ P, ρ.IsMinterm f s (gem ρ.free P) ↔
        Minimal (fun X => signed (graphRestrictFn f ρ) s X = true) P := by
  refine coord (gem ρ.free) ?_ ?_ ?_ ?_ (graphRestrictFn f ρ) (fun X => rfl) s
  · intro X u v h; exact (gem_adj.1 h).1
  · intro X Y
    constructor
    · rintro h ⟨e, he⟩ hX
      induction e using Sym2.ind with
      | _ u v => exact (gem_adj.1 (h (gem_adj.2 ⟨he, hX⟩))).2
    · intro h u v huv
      obtain ⟨h1, h2⟩ := gem_adj.1 huv
      exact gem_adj.2 ⟨h1, h h2⟩
  · intro Y hY
    refine ⟨{e | e.1 ∈ Y.edgeSet}, ?_⟩
    ext u v; rw [gem_adj]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hY h, h⟩⟩
  · intro X; ext u v
    rw [SimpleGraph.sdiff_adj, gem_adj, gem_adj]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, fun ⟨_, h2⟩ => h' h2⟩
    · rintro ⟨h, h'⟩; exact ⟨h, fun h2 => h' ⟨h, h2⟩⟩

theorem gem_surj {Λ Y : SimpleGraph V} (hY : Y ≤ Λ) : gem Λ {e | e.1 ∈ Y.edgeSet} = Y := by
  ext u v; rw [gem_adj]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hY h, h⟩⟩

theorem R_graphRestrict_le [Finite V] (f : SimpleGraph V → Bool) (ρ : Restriction (SimpleGraph V)) :
    R (graphRestrictFn f ρ) ≤ graphR f := by
  classical
  refine R_sim (graphFn f) _
    (fun Y => {e | e.1 ∈ ρ.fixed.edgeSet ∨ ∃ h : e.1 ∈ ρ.free.edgeSet, (⟨e.1, h⟩ : ρ.free.edgeSet) ∈ Y})
    (fun e => if he : e.1 ∈ ρ.free.edgeSet then .inr (⟨e.1, he⟩, false)
      else .inl (decide (e.1 ∈ ρ.fixed.edgeSet))) id ?_ Function.injective_id ?_
  · rintro Y ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      by_cases h : s(u, v) ∈ ρ.free.edgeSet
      · have hg : s(u, v) ∉ ρ.fixed.edgeSet := fun hg => by
          have := (disjoint_iff_inf_le.mp ρ.disjoint) (show (ρ.free ⊓ ρ.fixed).Adj u v from ⟨h, hg⟩)
          exact this
        simp only [bits, Set.mem_ofPred_eq, hg, false_or, h, exists_true_left, dif_pos]
        simp [bits]
      · simp only [bits, Set.mem_ofPred_eq, h, IsEmpty.exists_iff, or_false, dif_neg,
          not_false_iff, Sum.elim_inl, id]
  · intro Y
    simp only [graphRestrictFn, graphFn, id]
    congr 1
    ext u v
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
    change _ ∨ (gem ρ.free Y).Adj u v ↔ _
    rw [gem_adj]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact ⟨⟨⟨s(u, v), by simpa using h.ne⟩, Or.inl h, rfl⟩, h.ne⟩
      · exact ⟨⟨⟨s(u, v), by simpa using (ρ.free.mem_edgeSet.1 h).ne⟩, Or.inr ⟨h, h'⟩, rfl⟩,
          (ρ.free.mem_edgeSet.1 h).ne⟩
    · rintro ⟨⟨⟨e, he⟩, h1, h2⟩, -⟩
      simp only at h2; subst h2; exact h1

theorem R_signed {Ω : Type} [Finite Ω] (h : Set Ω → Bool) (s : Bool) : R (signed h s) = R h := by
  cases s
  · exact R_dual h
  · rfl

/-- Lemma 5 for graphs: a minterm of a restriction on either sign has at most `3 R(f)` edges. -/
theorem gminterm_card [Finite V] {f : SimpleGraph V → Bool} {ρ : Restriction (SimpleGraph V)}
    {s : Bool} {P : SimpleGraph V} (hP : ρ.IsMinterm f s P) : P.edgeSet.ncard ≤ 3 * graphR f := by
  have h1 := hP
  rw [← gem_surj hP.1.1] at h1
  have h2 := minterm_card (t := graphR f) ((R_signed _ s).trans_le (R_graphRestrict_le f ρ))
    (((gcoord s).2 _).1 h1)
  refine le_of_eq_of_le ?_ h2
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
    exists_eq_right_right]
  exact ⟨fun h => ⟨h, SimpleGraph.edgeSet_mono hP.1.1 h⟩, fun h => h.1⟩

end

section Swap
variable {V : Type} [Fintype V]

open Classical in
/-- Lemma 6. -/
theorem swap_bound (f : SimpleGraph V → Bool)
    (ρ : Restriction (SimpleGraph V)) (t : ℕ) (ht : R (graphRestrictFn f ρ) ≤ t)
    (S : Finset V) (hinter : Interchangeable f ρ S)
    (s : Bool) (P : SimpleGraph V) (hP : ρ.IsMinterm f s P)
    (d : ℕ) (hd : ∀ v : V, {u | u ∈ S ∧ P.Adj v u}.ncard ≤ d) :
    ({v | v ∈ S ∧ ∃ u, P.Adj v u}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by
  let ι := {σ : Equiv.Perm V // ∀ v, v ∉ S → σ v = v}
  let J := {j : V × V // j.1 ∈ S ∧ j.2 ∈ S}
  let act : J → ι → ι := fun j σ => ⟨Equiv.swap j.1.1 j.1.2 * σ.1, fun v hv => by
    rw [Equiv.Perm.mul_apply, σ.2 v hv]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ j.2.1)) (fun h => hv (h ▸ j.2.2))⟩
  have hmin : ∀ σ : ι, ρ.IsMinterm f s (gmap σ.1 P) := fun σ =>
    (inter_iff.1 hinter σ.1 σ.2).minterm hP
  let Q : ι → Set ρ.free.edgeSet := fun σ => {e | e.1 ∈ (gmap σ.1 P).edgeSet}
  have hQ : ∀ σ, Minimal (fun X => signed (graphRestrictFn f ρ) s X = true) (Q σ) := fun σ =>
    ((gcoord s).2 _).1 (by rw [gem_surj (hmin σ).1.1]; exact hmin σ)
  have : Nonempty ι := ⟨⟨1, fun _ _ => rfl⟩⟩
  have hmem : ∀ σ : ι, ∀ v, σ.1.symm v ∈ S ↔ v ∈ S := by
    intro σ v
    constructor
    · intro h; by_contra hv
      have := σ.2 v hv
      rw [← this, Equiv.symm_apply_apply] at h; exact hv h
    · intro h; by_contra hv
      have := σ.2 _ hv
      rw [Equiv.apply_symm_apply] at this; exact hv (this ▸ h)
  have hdeg : ∀ σ : ι, ∀ v, (S.filter fun u => (gmap σ.1 P).Adj v u).card ≤ d := by
    intro σ v
    refine le_trans ?_ (hd (σ.1.symm v))
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ σ.1.symm.injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu
    exact ⟨(hmem σ u).2 hu.1, (gmap_adj _ _ _ _).1 hu.2⟩
  have hk : ∀ σ : ι, (S.filter fun u => ∃ w, (gmap σ.1 P).Adj u w).card =
      {v | v ∈ S ∧ ∃ u, P.Adj v u}.ncard := by
    intro σ
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ σ.1.symm.injective]
    congr 1; ext v
    simp only [Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu, w, hw⟩, rfl⟩
      exact ⟨(hmem σ u).2 hu, _, (gmap_adj _ _ _ _).1 hw⟩
    · rintro ⟨hv, u, hu⟩
      refine ⟨σ.1 v, ⟨?_, σ.1 u, (gmap_adj' _ _ _ _).2 hu⟩, by simp⟩
      rw [← hmem σ]; simpa using hv
  have hsw : ∀ (j : J) (σ : ι) (a b : V), (gmap (act j σ).1 P).Adj a b ↔
      (gmap σ.1 P).Adj (Equiv.swap j.1.1 j.1.2 a) (Equiv.swap j.1.1 j.1.2 b) := by
    intro j σ a b
    rw [show (act j σ).1 = Equiv.swap j.1.1 j.1.2 * σ.1 from rfl, ← gmap_trans, gmap_adj]
    simp
  have key := swap_abstract (t := t) ((R_signed _ s).trans_le ht) Q hQ act
    (by intro j σ; apply Subtype.ext
        change Equiv.swap _ _ * (Equiv.swap _ _ * σ.1) = σ.1
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul])
    ({v | v ∈ S ∧ ∃ u, P.Adj v u}.ncard * ((S.card : ℝ) - d - 1)) (4 * d) (by positivity) ?_ ?_
  · linarith
  · -- lower count
    intro σ
    set G := gmap σ.1 P with hG
    set N := S.filter fun u => ∃ w, G.Adj u w with hN
    have hx : ∀ u : V, ∃ x, u ∈ N → G.Adj u x := fun u => by
      by_cases hu : u ∈ N
      · exact (Finset.mem_filter.1 hu).2.imp fun x hx _ => hx
      · exact ⟨u, fun h => absurd h hu⟩
    choose x hx using hx
    let T₀ : Finset (V × V) := N.biUnion fun u =>
      (S.filter fun v => v ≠ x u ∧ ¬ G.Adj (x u) v).image fun v => (u, v)
    have hT₀ : ∀ j ∈ T₀, j.1 ∈ N ∧ j.2 ∈ S ∧ j.2 ≠ x j.1 ∧ ¬ G.Adj (x j.1) j.2 := by
      intro j hj
      simp only [T₀, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hj
      obtain ⟨u, hu, v, hv, rfl⟩ := hj
      exact ⟨hN ▸ by simpa [hN] using hu, hv⟩
    refine ⟨T₀.subtype fun j => j.1 ∈ S ∧ j.2 ∈ S, ?_, ?_⟩
    · have h1 : (T₀.subtype fun j => j.1 ∈ S ∧ j.2 ∈ S).card = T₀.card := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem]
        intro j hj
        exact ⟨(Finset.mem_filter.1 (hT₀ j hj).1).1, (hT₀ j hj).2.1⟩
      rw [h1, Finset.card_biUnion]
      · push_cast
        rw [← hk σ, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)]
        have h2 : S.card ≤ (S.filter fun v => v ≠ x u ∧ ¬ G.Adj (x u) v).card + (d + 1) := by
          calc S.card ≤ ((S.filter fun v => v ≠ x u ∧ ¬ G.Adj (x u) v) ∪
              ((S.filter fun v => G.Adj (x u) v) ∪ {x u})).card := by
                apply Finset.card_le_card
                intro v hv
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, hv, true_and]
                tauto
            _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left
                ((Finset.card_union_le _ _).trans (by
                  rw [Finset.card_singleton]; exact Nat.add_le_add_right (hdeg σ _) 1)) _)
        have h3 : (S.card : ℝ) ≤ (S.filter fun v => v ≠ x u ∧ ¬ G.Adj (x u) v).card + (d + 1) := by
          exact_mod_cast h2
        linarith
      · intro u _ u' _ huu'
        rw [Function.onFun, Finset.disjoint_left]
        intro j hj hj'
        simp only [Finset.mem_image] at hj hj'
        obtain ⟨v, -, rfl⟩ := hj
        obtain ⟨v', -, h⟩ := hj'
        exact huu' (Prod.ext_iff.1 h).1.symm
    · rintro ⟨⟨u, v⟩, hj⟩ hjT
      have h1 := hT₀ (u, v) (Finset.mem_subtype.1 hjT)
      have hux := hx u h1.1
      simp only at h1
      have hfree : s(u, x u) ∈ ρ.free.edgeSet := (hmin σ).1.1 hux
      refine ⟨⟨s(u, x u), hfree⟩, hux, ?_⟩
      change ¬ (gmap (act _ σ).1 P).Adj u (x u)
      rw [hsw]
      simp only [Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne hux.ne.symm h1.2.2.1.symm]
      exact fun h => h1.2.2.2 h.symm
  · -- upper count
    rintro σ ⟨e, he⟩ heQ
    induction e using Sym2.ind with
    | _ y z =>
    set G := gmap σ.1 P with hG
    have hyz : ¬ G.Adj y z := heQ
    let Ay := (S.filter fun w => G.Adj z w)
    let Az := (S.filter fun w => G.Adj y w)
    let B : Finset (V × V) := (Ay.image (fun w => (y, w)) ∪ Ay.image (fun w => (w, y))) ∪
      (Az.image (fun w => (z, w)) ∪ Az.image (fun w => (w, z)))
    have hB : B.card ≤ 4 * d := by
      have a1 : Ay.card ≤ d := hdeg σ z
      have a2 : Az.card ≤ d := hdeg σ y
      have : B.card ≤ _ := Finset.card_union_le (Ay.image (fun w => (y, w)) ∪ Ay.image (fun w => (w, y)))
        (Az.image (fun w => (z, w)) ∪ Az.image (fun w => (w, z)))
      have := Finset.card_union_le (Ay.image (fun w => (y, w))) (Ay.image (fun w => (w, y)))
      have := Finset.card_union_le (Az.image (fun w => (z, w))) (Az.image (fun w => (w, z)))
      have := Finset.card_image_le (s := Ay) (f := fun w => (y, w))
      have := Finset.card_image_le (s := Ay) (f := fun w => (w, y))
      have := Finset.card_image_le (s := Az) (f := fun w => (z, w))
      have := Finset.card_image_le (s := Az) (f := fun w => (w, z))
      omega
    have : ({j : J | (⟨s(y, z), he⟩ : ρ.free.edgeSet) ∈ Q (act j σ)}.ncard : ℕ) ≤ B.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      rintro _ ⟨⟨⟨u, v⟩, hu, hv⟩, hj, rfl⟩
      have h1 : (gmap (act ⟨(u, v), hu, hv⟩ σ).1 P).Adj y z := hj
      rw [hsw] at h1
      simp only at h1 hu hv
      have hne : y ≠ z := (ρ.free.mem_edgeSet.1 he).ne
      simp only [B, Ay, Az, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq]
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h1
      split_ifs at h1 with a b c a' b' c' d' e' f'
      all_goals first
        | exact absurd h1 hyz
        | exact absurd h1.symm hyz
        | exact absurd (a.trans b.symm) hne
        | exact absurd (a'.trans d'.symm) hne
        | exact absurd h1 (G.loopless.irrefl _)
        | (subst_vars; simp_all [SimpleGraph.adj_comm])
    exact_mod_cast this.trans hB

end Swap
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

section
variable {V : Type}

theorem symm_mem_iff {T S : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ T → σ v = v)
    (h : T ⊆ S ∨ Disjoint T S) (v : V) : σ.symm v ∈ S ↔ v ∈ S := by
  have h1 : ∀ v, v ∉ T → σ.symm v = v := fun v hv => by rw [Equiv.symm_apply_eq, hσ v hv]
  have h2 : ∀ v, v ∈ T → σ.symm v ∈ T := fun v hv => by
    by_contra hc
    have := hσ _ hc
    rw [Equiv.apply_symm_apply] at this
    exact hc (this ▸ hv)
  by_cases hv : v ∈ T
  · rcases h with h | h
    · exact ⟨fun _ => h hv, fun _ => h (h2 v hv)⟩
    · exact ⟨fun h' => absurd h' (Finset.disjoint_left.1 h (h2 v hv)),
        fun h' => absurd h' (Finset.disjoint_left.1 h hv)⟩
  · rw [h1 v hv]

theorem mem_perm_iff {T S : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ T → σ v = v)
    (h : T ⊆ S ∨ Disjoint T S) (v : V) : σ v ∈ S ↔ v ∈ S := by
  have := symm_mem_iff hσ h (σ v)
  rwa [Equiv.symm_apply_apply, Iff.comm] at this

theorem gmap_fix {σ : Equiv.Perm V} {G : SimpleGraph V}
    (h : ∀ u v, G.Adj (σ.symm u) (σ.symm v) ↔ G.Adj u v) : gmap σ G = G := by
  ext u v; rw [gmap_adj, h]

/-- All pairs touching `A`. -/
def star (A : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∈ A ∨ v ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem star_adj {A : Finset V} {u v : V} : (star A).Adj u v ↔ u ≠ v ∧ (u ∈ A ∨ v ∈ A) := Iff.rfl
theorem completeOn_adj {A : Finset V} {u v : V} :
    (completeOn A).Adj u v ↔ u ≠ v ∧ u ∈ A ∧ v ∈ A := Iff.rfl

theorem gmap_star {A T : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ T → σ v = v)
    (h : T ⊆ A ∨ Disjoint T A) : gmap σ (star A) = star A :=
  gmap_fix fun u v => by simp only [star_adj, symm_mem_iff hσ h, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem gmap_completeOn {A T : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ T → σ v = v)
    (h : T ⊆ A ∨ Disjoint T A) : gmap σ (completeOn A) = completeOn A :=
  gmap_fix fun u v => by
    simp only [completeOn_adj, symm_mem_iff hσ h, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem twoCliques_adj {A B : Finset V} {u v : V} :
    (twoCliques A B).Adj u v ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) := by
  simp only [twoCliques, SimpleGraph.sup_adj, completeOn_adj]; tauto

theorem biclique_adj {A B : Finset V} {u v : V} :
    (biclique A B).Adj u v ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := Iff.rfl

theorem gmap_twoCliques {A B T : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ T → σ v = v)
    (hA : T ⊆ A ∨ Disjoint T A) (hB : T ⊆ B ∨ Disjoint T B) :
    gmap σ (twoCliques A B) = twoCliques A B :=
  gmap_fix fun u v => by
    simp only [twoCliques_adj, symm_mem_iff hσ hA, symm_mem_iff hσ hB, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]

theorem gmap_biclique {A B T : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ T → σ v = v)
    (hA : T ⊆ A ∨ Disjoint T A) (hB : T ⊆ B ∨ Disjoint T B) :
    gmap σ (biclique A B) = biclique A B :=
  gmap_fix fun u v => by
    simp only [biclique_adj, symm_mem_iff hσ hA, symm_mem_iff hσ hB, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]

theorem Interchangeable.narrow' {f : SimpleGraph V → Bool} {ρ : Restriction (SimpleGraph V)}
    {S : Finset V} (h : Interchangeable f ρ S) {Λ : SimpleGraph V}
    (hΛ : ∀ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) → gmap σ Λ = Λ) (b : Bool) :
    Interchangeable f (ρ.narrow Λ b) S :=
  fun σ hσ => (inter_iff.1 h σ hσ).narrow (hΛ σ hσ) b

/-- Degree sums over a set are at most twice the number of edges. -/
theorem sum_deg_le [Fintype V] (P : SimpleGraph V) (A : Finset V) :
    ∑ v ∈ A, (P.neighborSet v).ncard ≤ 2 * P.edgeSet.ncard := by
  classical
  calc ∑ v ∈ A, (P.neighborSet v).ncard = ∑ v ∈ A, P.degree v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    _ ≤ ∑ v, P.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * P.edgeFinset.card := P.sum_degrees_eq_twice_card_edges
    _ = _ := by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Numeric facts about the cutoff. -/
theorem cutoff_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cutoff n ∧ Real.sqrt n ≤ cutoff n ∧ (cutoff n : ℝ) ≤ 2 * Real.sqrt n := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have h2 : Real.sqrt n ≤ cutoff n := Nat.le_ceil _
  have h3 : (cutoff n : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  refine ⟨?_, h2, by linarith⟩
  exact_mod_cast h1.trans h2

theorem rpow_three_halves (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg (by positivity) (by norm_num)
    (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- `c √n ≤ ε n` for `n ≥ (c/ε)²`. -/
theorem sqrt_small {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    c * Real.sqrt n ≤ ε * n := by
  refine ⟨⌈(c / ε) ^ 2⌉₊, fun n hn => ?_⟩
  have h1 : (c / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : c / ε ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h1
  have h3 : c ≤ ε * Real.sqrt n := by rw [div_le_iff₀ hε] at h2; linarith
  calc c * Real.sqrt n ≤ ε * Real.sqrt n * Real.sqrt n := by gcongr
    _ = ε * n := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

end

section Cover
variable {n : ℕ} {f : SimpleGraph (Fin n) → Bool}

/-- The admissible restrictions of Lemma 7: two disjoint interchangeable classes carrying all
free pairs. -/
structure Adm (f : SimpleGraph (Fin n) → Bool) (ρ : Restriction (SimpleGraph (Fin n)))
    (S₁ S₂ : Finset (Fin n)) : Prop where
  i₁ : Interchangeable f ρ S₁
  i₂ : Interchangeable f ρ S₂
  disj : Disjoint S₁ S₂
  free : ∀ u v, ρ.free.Adj u v → u ∈ S₁ ∪ S₂

theorem Adm.star {ρ : Restriction (SimpleGraph (Fin n))} {S₁ S₂ : Finset (Fin n)}
    (h : Adm f ρ S₁ S₂) (A : Finset (Fin n)) (b : Bool) :
    Adm f (ρ.narrow (Aux.star A)ᶜ b) (S₁ \ A) (S₂ \ A) := by
  have key : ∀ S : Finset (Fin n), ∀ σ : Equiv.Perm (Fin n), (∀ v, v ∉ S \ A → σ v = v) →
      gmap σ (Aux.star A)ᶜ = (Aux.star A)ᶜ := fun S σ hσ => by
    rw [map_compl, gmap_star hσ (Or.inr Finset.sdiff_disjoint)]
  refine ⟨Interchangeable.narrow' (Interchangeable.mono' h.i₁ Finset.sdiff_subset) (key S₁) b,
    Interchangeable.narrow' (Interchangeable.mono' h.i₂ Finset.sdiff_subset) (key S₂) b,
    h.disj.mono Finset.sdiff_subset Finset.sdiff_subset, fun u v huv => ?_⟩
  rw [narrow_free, SimpleGraph.inf_adj, SimpleGraph.compl_adj, star_adj] at huv
  have h1 := h.free u v huv.1
  have h2 : u ∉ A := fun hu => huv.2.2 ⟨huv.2.1, Or.inl hu⟩
  rw [← Finset.union_sdiff_distrib]
  exact Finset.mem_sdiff.2 ⟨h1, h2⟩

/-- Claim 1 of Lemma 7. -/
theorem claim1 {ρ : Restriction (SimpleGraph (Fin n))} {S₁ S₂ : Finset (Fin n)} (hm : Monotone f)
    (hA : Adm f ρ S₁ S₂) {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : δ ≤ α / 12) (hn : 1 ≤ n)
    (hT : (graphR f : ℝ) ≤ δ * (n * Real.sqrt n)) (hs₁ : α * n ≤ S₁.card) (hs₂ : α * n ≤ S₂.card)
    (hbig : 3 * Real.sqrt n ≤ α / 4 * n) {s : Bool} (hne : ρ.Accepts f s ρ.free) :
    ∃ C ⊆ S₁ ∪ S₂, ρ.Accepts f s (ρ.free ⊓ Aux.star C) ∧ (C.card : ℝ) ≤ 390 * δ / α * n := by
  classical
  obtain ⟨hd1, hd2, hd3⟩ := cutoff_bounds hn
  set d := cutoff n with hd
  set q := Real.sqrt n with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hqq : q * q = n := Real.mul_self_sqrt (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ graphR f := Nat.cast_nonneg _
  have hδ0 : 0 ≤ δ := by
    by_contra hc; push Not at hc
    have : δ * (n * q) < 0 := mul_neg_of_neg_of_pos hc (by positivity)
    linarith
  obtain ⟨P, -, hP⟩ := exists_minterm hne
  have hPc : (P.edgeSet.ncard : ℝ) ≤ 3 * graphR f := by exact_mod_cast gminterm_card hP
  let H : Finset (Fin n) := Finset.univ.filter fun v => d < (P.neighborSet v).ncard
  have hH : (H.card : ℝ) ≤ 6 * δ * n := by
    have h1 : H.card * d ≤ ∑ v ∈ H, (P.neighborSet v).ncard := by
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v hv => (Finset.mem_filter.1 hv).2.le
    have h2 : (H.card : ℝ) * d ≤ 2 * P.edgeSet.ncard := by exact_mod_cast h1.trans (sum_deg_le P H)
    have h3 : (H.card : ℝ) * q ≤ 6 * δ * n * q := by
      calc (H.card : ℝ) * q ≤ H.card * d := by gcongr
        _ ≤ 6 * δ * n * q := by linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  set Λ := (Aux.star H)ᶜ with hΛ
  have hA' := hA.star H s
  have hPs : P ≤ (P ⊓ Λ) ⊔ ρ.free \ Λ := by
    intro u v huv
    by_cases h : Λ.Adj u v
    · exact Or.inl ⟨huv, h⟩
    · exact Or.inr ⟨hP.1.1 huv, h⟩
  have hacc : (ρ.narrow Λ s).Accepts f s (P ⊓ Λ) := by
    rw [narrow_accepts_fill (inf_le_inf_right _ hP.1.1)]
    exact accepts_mono hm hP.1 hPs (sup_le (inf_le_left.trans hP.1.1) sdiff_le)
  obtain ⟨P', hP'le, hP'⟩ := exists_minterm hacc
  have hdeg : ∀ S : Finset (Fin n), ∀ v, {u | u ∈ S ∧ P'.Adj v u}.ncard ≤ d := by
    intro S v
    by_cases hv : v ∈ H
    · have : {u | u ∈ S ∧ P'.Adj v u} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h⟩
        have h2 : Λ.Adj v u := (hP'le h).2
        rw [hΛ, SimpleGraph.compl_adj, star_adj] at h2
        exact h2.2 ⟨h2.1, Or.inl hv⟩
      rw [this]; simp
    · have h1 : (P.neighborSet v).ncard ≤ d := by
        by_contra hc; exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hc⟩)
      exact (Set.ncard_le_ncard (fun u hu => (hP'le hu.2).1) (Set.toFinite _)).trans h1
  have hswap : ∀ S : Finset (Fin n), α * n ≤ S.card → Interchangeable f (ρ.narrow Λ s) (S \ H) →
      (({v | v ∈ S \ H ∧ ∃ u, P'.Adj v u}.ncard : ℕ) : ℝ) ≤ 192 * δ / α * n := by
    intro S hS hi
    have h1 := swap_bound f (ρ.narrow Λ s) (graphR f) (R_graphRestrict_le f _) (S \ H) hi s P' hP' d
      (hdeg _)
    set k : ℝ := (({v | v ∈ S \ H ∧ ∃ u, P'.Adj v u}.ncard : ℕ) : ℝ)
    have hk : 0 ≤ k := Nat.cast_nonneg _
    have h2 : (S.card : ℝ) - H.card ≤ (S \ H).card := by
      have := Finset.le_card_sdiff H S
      have h3 : (S.card : ℝ) ≤ (S \ H).card + H.card := by exact_mod_cast (by omega)
      linarith
    have h4 : α / 4 * n ≤ ((S \ H).card : ℝ) - d - 1 := by
      have : 6 * δ * n ≤ α / 2 * n := by nlinarith
      nlinarith
    have h5 : k * (α / 4 * n) ≤ 24 * (δ * (n * q)) * (2 * q) :=
      (mul_le_mul_of_nonneg_left h4 hk).trans (h1.trans (by gcongr))
    have h6 : k * (α / 4) * n ≤ 48 * δ * n * n := by nlinarith
    have h7 : k * (α / 4) ≤ 48 * δ * n := le_of_mul_le_mul_right h6 hn0
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
  let N₁ := (S₁ \ H).filter fun v => ∃ u, P'.Adj v u
  let N₂ := (S₂ \ H).filter fun v => ∃ u, P'.Adj v u
  have hN₁ : (N₁.card : ℝ) ≤ 192 * δ / α * n := by
    have := hswap S₁ hs₁ hA'.i₁
    rwa [show {v | v ∈ S₁ \ H ∧ ∃ u, P'.Adj v u} = (N₁ : Set (Fin n)) by ext; simp [N₁],
      Set.ncard_coe_finset] at this
  have hN₂ : (N₂.card : ℝ) ≤ 192 * δ / α * n := by
    have := hswap S₂ hs₂ hA'.i₂
    rwa [show {v | v ∈ S₂ \ H ∧ ∃ u, P'.Adj v u} = (N₂ : Set (Fin n)) by ext; simp [N₂],
      Set.ncard_coe_finset] at this
  let C := (H ∪ (N₁ ∪ N₂)).filter (· ∈ S₁ ∪ S₂)
  refine ⟨C, fun v hv => (Finset.mem_filter.1 hv).2, ?_, ?_⟩
  · have h1 := (narrow_accepts_fill hP'.1.1).1 hP'.1
    refine accepts_mono hm h1 (sup_le ?_ ?_) inf_le_left
    · intro u v huv
      have hfree := hP'.1.1 huv
      refine ⟨hfree.1, huv.ne, Or.inl ?_⟩
      have h2 := hA'.free u v hfree
      refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ ?_, hA.free u v hfree.1⟩
      rcases Finset.mem_union.1 h2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h2, v, huv⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, v, huv⟩)
    · intro u v huv
      rw [SimpleGraph.sdiff_adj, hΛ, SimpleGraph.compl_adj] at huv
      refine ⟨huv.1, huv.1.ne, ?_⟩
      have h3 : (Aux.star H).Adj u v := by
        by_contra hc; exact huv.2 ⟨huv.1.ne, hc⟩
      rcases h3.2 with h | h
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_union_left _ h, hA.free u v huv.1⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_union_left _ h, hA.free v u huv.1.symm⟩)
  · have h1 : C.card ≤ H.card + (N₁.card + N₂.card) :=
      (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h2 : (C.card : ℝ) ≤ H.card + (N₁.card + N₂.card) := by exact_mod_cast h1
    have h3 : 6 * δ * n ≤ 6 * δ / α * n := by
      gcongr; rw [le_div_iff₀ hα]; nlinarith
    have e : 390 * δ / α * n = 6 * δ / α * n + (192 * δ / α * n + 192 * δ / α * n) := by ring
    linarith

/-- Claim 2 of Lemma 7. -/
theorem claim2 {ρ : Restriction (SimpleGraph (Fin n))} {S₁ S₂ : Finset (Fin n)} (hm : Monotone f)
    (hA : Adm f ρ S₁ S₂) {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : δ ≤ α / 12) (hn : 1 ≤ n)
    (hT : (graphR f : ℝ) ≤ δ * (n * Real.sqrt n)) (hs₁ : α * n ≤ S₁.card) (hs₂ : α * n ≤ S₂.card)
    (hbig : 3 * Real.sqrt n ≤ α / 4 * n) (hne : ρ.Nonconstant f) {s : Bool}
    {X : SimpleGraph (Fin n)} (hX : ρ.Accepts f s X) {R : Finset (Fin n)} (hXR : X ≤ completeOn R) :
    α * n < 390 * δ / α * n + R.card := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨C, hCS, hC, hcard⟩ := claim1 hm hA hα hα1 hδ hn hT hs₁ hs₂ hbig
    ((nonconstant_iff hm (!s)).1 hne).1
  have mv : ∀ S : Finset (Fin n), α * n ≤ S.card → ∃ σ : Equiv.Perm (Fin n),
      (∀ v, v ∉ S → σ v = v) ∧ ∀ a ∈ C ∩ S, σ a ∈ S \ R := by
    intro S hS
    refine exists_perm_into Finset.inter_subset_right Finset.sdiff_subset ?_
    have h1 : (C ∩ S).card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
    have h2 := Finset.le_card_sdiff R S
    have h3 : C.card + R.card ≤ S.card := by
      have : (C.card : ℝ) + R.card ≤ S.card := by linarith
      exact_mod_cast this
    omega
  obtain ⟨σ₁, h1, h1'⟩ := mv S₁ hs₁
  obtain ⟨σ₂, h2, h2'⟩ := mv S₂ hs₂
  have hp := (inter_iff.1 hA.i₁ σ₁ h1).trans (inter_iff.1 hA.i₂ σ₂ h2)
  have hacc := hp.accepts hC
  refine nonpacking hm hX hacc ?_
  rw [disjoint_iff_inf_le]
  intro u v huv
  have h3 := hXR huv.1
  have h4 := huv.2
  simp only [OrderIso.trans_apply, gmap_adj] at h4
  have h5 := h4.2.2
  have mvd : ∀ w, σ₁.symm (σ₂.symm w) ∈ C → w ∈ R → False := by
    intro w hw hwR
    rcases Finset.mem_union.1 (hCS hw) with h | h
    · have h6 := h1' _ (Finset.mem_inter.2 ⟨hw, h⟩)
      rw [Equiv.apply_symm_apply] at h6
      have h7 := Finset.mem_sdiff.1 h6
      have h8 := (symm_mem_iff h2 (Or.inr hA.disj.symm) w).1 h7.1
      have h9 := h2 w (Finset.disjoint_left.1 hA.disj h8)
      have h10 : σ₂.symm w = w := by rw [Equiv.symm_apply_eq, h9]
      rw [h10] at h7; exact h7.2 hwR
    · have h6 : σ₂.symm w ∈ S₂ := by
        have := (mem_perm_iff h1 (Or.inr hA.disj) _).2 h
        rwa [Equiv.apply_symm_apply] at this
      have h7 : σ₁.symm (σ₂.symm w) = σ₂.symm w := by
        rw [Equiv.symm_apply_eq, h1 _ (Finset.disjoint_right.1 hA.disj h6)]
      rw [h7] at hw h
      have h8 := h2' _ (Finset.mem_inter.2 ⟨hw, h⟩)
      rw [Equiv.apply_symm_apply] at h8
      exact (Finset.mem_sdiff.1 h8).2 hwR
  rcases h5 with h5 | h5
  · exact mvd _ h5 h3.2.1
  · exact mvd _ h5 h3.2.2

/-- Lemma 7 for admissible restrictions. -/
theorem cover_adm {ρ : Restriction (SimpleGraph (Fin n))} {S₁ S₂ : Finset (Fin n)} (hm : Monotone f)
    (hA : Adm f ρ S₁ S₂) {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : δ ≤ α ^ 2 / 4000) (hn : 1 ≤ n)
    (hT : (graphR f : ℝ) ≤ δ * (n * Real.sqrt n)) (hs₁ : α * n ≤ S₁.card) (hs₂ : α * n ≤ S₂.card)
    (hbig : 100 * Real.sqrt n ≤ α * n) (hne : ρ.Nonconstant f) (s : Bool) :
    ∃ C : Finset (Fin n), ρ.Accepts f s (ρ.free ⊓ Aux.star C) ∧ C.card < cutoff n := by
  classical
  obtain ⟨hd1, hd2, hd3⟩ := cutoff_bounds hn
  set d := cutoff n with hd
  set q := Real.sqrt n with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hqq : q * q = n := Real.mul_self_sqrt (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ graphR f := Nat.cast_nonneg _
  have hδ0 : 0 ≤ δ := by
    by_contra hc; push Not at hc
    have : δ * (n * q) < 0 := mul_neg_of_neg_of_pos hc (by positivity)
    linarith
  have hδα : δ / α ≤ α / 4000 := by rw [div_le_iff₀ hα]; linarith [sq α, hδ]
  have hδ12 : δ ≤ α / 2 / 12 := by nlinarith
  obtain ⟨C₀, -, hC₀, hcard₀⟩ := claim1 hm hA hα hα1 (by linarith) hn hT hs₁ hs₂ (by linarith)
    ((nonconstant_iff hm s).1 hne).1
  obtain ⟨C, hCC, hCmin⟩ := (Set.toFinite {C : Finset (Fin n) |
    ρ.Accepts f s (ρ.free ⊓ Aux.star C)}).exists_le_minimal hC₀
  refine ⟨C, hCmin.1, ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨P, hPle, hP⟩ := exists_minterm hCmin.1
  have hPc : (P.edgeSet.ncard : ℝ) ≤ 3 * graphR f := by exact_mod_cast gminterm_card hP
  have hCpos : C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨c, hcC, hcdeg⟩ : ∃ c ∈ C, ((P.neighborSet c).ncard : ℝ) ≤ 6 * δ * n := by
    by_contra hc
    push Not at hc
    have h1 : (C.card : ℝ) * (6 * δ * n) < ∑ v ∈ C, ((P.neighborSet v).ncard : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hCpos fun v hv => hc v hv
    have h2 : ∑ v ∈ C, ((P.neighborSet v).ncard : ℝ) ≤ 2 * P.edgeSet.ncard := by
      exact_mod_cast sum_deg_le P C
    have h3 : q * (6 * δ * n) ≤ C.card * (6 * δ * n) := by
      gcongr; exact hd2.trans (by exact_mod_cast hge)
    nlinarith
  set A := C.erase c with hAdef
  set Λ := (Aux.star A)ᶜ with hΛ
  have hA' := hA.star A s
  have hAcard : (A.card : ℝ) ≤ α / 2 * n := by
    have h1 : A.card ≤ C₀.card := Finset.card_le_card ((Finset.erase_subset _ _).trans hCC)
    have h2 : (A.card : ℝ) ≤ C₀.card := by exact_mod_cast h1
    have h3 : 390 * δ / α * n ≤ α / 2 * n := by
      refine mul_le_mul_of_nonneg_right ?_ hn0.le
      rw [div_le_iff₀ hα]; nlinarith
    linarith
  have hsz : ∀ S : Finset (Fin n), α * n ≤ S.card → α / 2 * n ≤ (S \ A).card := by
    intro S hS
    have := Finset.le_card_sdiff A S
    have h3 : (S.card : ℝ) ≤ (S \ A).card + A.card := by exact_mod_cast (by omega)
    linarith
  have hPs : P ≤ (P ⊓ Λ) ⊔ ρ.free \ Λ := by
    intro u v huv
    by_cases h : Λ.Adj u v
    · exact Or.inl ⟨huv, h⟩
    · exact Or.inr ⟨hP.1.1 huv, h⟩
  have hacc : (ρ.narrow Λ s).Accepts f s (P ⊓ Λ) := by
    rw [narrow_accepts_fill (inf_le_inf_right _ hP.1.1)]
    exact accepts_mono hm hP.1 hPs (sup_le (inf_le_left.trans hP.1.1) sdiff_le)
  have hrej : ¬ (ρ.narrow Λ s).Accepts f s ⊥ := by
    rw [narrow_accepts_fill bot_le, bot_sup_eq]
    intro h
    have h1 : ρ.free \ Λ = ρ.free ⊓ Aux.star A := by rw [hΛ, sdiff_compl]
    rw [h1] at h
    have := hCmin.2 h (Finset.erase_subset _ _) hcC
    exact (Finset.notMem_erase c C) this
  have hne' : (ρ.narrow Λ s).Nonconstant f :=
    (nonconstant_iff hm s).2 ⟨accepts_mono hm hacc hacc.1 le_rfl, hrej⟩
  have hXR : P ⊓ Λ ≤ completeOn (insert c (P.neighborSet c).toFinset) := by
    intro u v huv
    have h1 := (hPle huv.1).2.2
    have h2 := huv.2
    rw [hΛ, SimpleGraph.compl_adj, star_adj] at h2
    have h3 : u ∉ A ∧ v ∉ A := by
      constructor <;> intro h <;> exact h2.2 ⟨huv.1.ne, by tauto⟩
    have h4 : ∀ w, w ∈ C → w ∉ A → w = c := fun w hw hwA => by
      by_contra hne; exact hwA (Finset.mem_erase.2 ⟨hne, hw⟩)
    refine ⟨huv.1.ne, ?_⟩
    rcases h1 with h | h
    · have := h4 u h h3.1; subst this
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (by simpa using huv.1)⟩
    · have := h4 v h h3.2; subst this
      exact ⟨Finset.mem_insert_of_mem (by simpa using huv.1.symm), Finset.mem_insert_self _ _⟩
  have h1 := claim2 hm hA' (half_pos hα) (by linarith) hδ12 hn hT (hsz _ hs₁) (hsz _ hs₂)
    (by linarith) hne' hacc hXR
  have h2 : ((insert c (P.neighborSet c).toFinset).card : ℝ) ≤ 6 * δ * n + 1 := by
    have := Finset.card_insert_le c (P.neighborSet c).toFinset
    rw [← Set.ncard_eq_toFinset_card'] at this
    have h3 : ((insert c (P.neighborSet c).toFinset).card : ℝ) ≤ (P.neighborSet c).ncard + 1 := by
      exact_mod_cast this
    linarith
  have h3 : 390 * δ / (α / 2) * n ≤ α / 5 * n := by
    have : 390 * δ / (α / 2) = 780 * (δ / α) := by field_simp; ring
    rw [this]; gcongr; linarith
  have h4 : 6 * δ * n ≤ α / 10 * n := by gcongr; nlinarith
  nlinarith

end Cover
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

section
variable {V : Type} [DecidableEq V]

/-- Move finitely many disjoint sets simultaneously. -/
theorem exists_perm_family {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset V} (D E : ι → Finset V)
    (hD : ∀ i, D i ⊆ S) (hE : ∀ i, E i ⊆ S) (dD : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (dE : ∀ i j, i ≠ j → Disjoint (E i) (E j)) (hc : ∀ i, (D i).card ≤ (E i).card) :
    ∃ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) ∧ ∀ i, ∀ a ∈ D i, σ a ∈ E i := by
  classical
  have h1 : ∀ i, ∃ g : V → V, (∀ a ∈ D i, g a ∈ E i) ∧ Set.InjOn g (D i) := by
    intro i
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (hc i)
    let e := Finset.equivOfCardEq hTc.symm
    refine ⟨fun v => if hv : v ∈ D i then (e ⟨v, hv⟩ : V) else v, fun a ha => ?_, ?_⟩
    · simp only [ha, dif_pos]; exact hT (e ⟨a, ha⟩).2
    · intro a ha b hb hab
      have ha' : a ∈ D i := ha
      have hb' : b ∈ D i := hb
      simp only [ha', hb', dif_pos] at hab
      simpa using e.injective (Subtype.ext hab)
  choose g hg hinj using h1
  have hidx : ∀ i, ∀ a ∈ D i, ∀ h : ∃ j, a ∈ D j, h.choose = i := by
    intro i a ha h
    by_contra hne
    exact Finset.disjoint_left.1 (dD _ _ hne) h.choose_spec ha
  let G : V → V := fun v => if h : ∃ j, v ∈ D j then g h.choose v else v
  have hG : ∀ i, ∀ a ∈ D i, G a = g i a := by
    intro i a ha
    have h : ∃ j, a ∈ D j := ⟨i, ha⟩
    simp only [G, h, dif_pos, hidx i a ha h]
  obtain ⟨σ, h2, h3⟩ := exists_perm (S := S) (A := Finset.univ.biUnion D)
    (Finset.biUnion_subset.2 fun i _ => hD i) G
    (fun a ha => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ha
      rw [hG i a hi]; exact hE i (hg i a hi))
    (fun a ha b hb hab => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hb)
      rw [hG i a hi, hG j b hj] at hab
      by_cases hij : i = j
      · subst hij; exact hinj i hi hj hab
      · exact absurd (hab ▸ hg i a hi) (Finset.disjoint_right.1 (dE i j hij) (hg j b hj)))
  exact ⟨σ, h2, fun i a ha => by
    rw [h3 a (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩), hG i a ha]; exact hg i a ha⟩

theorem disj4 {a b c d : Finset V} (h1 : Disjoint a b) (h2 : Disjoint a c) (h3 : Disjoint a d)
    (h4 : Disjoint b c) (h5 : Disjoint b d) (h6 : Disjoint c d) :
    ∀ i j : Fin 4, i ≠ j → Disjoint ((![a, b, c, d] : Fin 4 → Finset V) i)
      ((![a, b, c, d] : Fin 4 → Finset V) j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h1
  · exact h2
  · exact h3
  · exact h1.symm
  · exact absurd rfl hij
  · exact h4
  · exact h5
  · exact h2.symm
  · exact h4.symm
  · exact absurd rfl hij
  · exact h6
  · exact h3.symm
  · exact h5.symm
  · exact h6.symm
  · exact absurd rfl hij

/-- A permutation mapping `A` into a set of the same size maps it onto that set. -/
theorem symm_mem_of_card {A B : Finset V} {σ : Equiv.Perm V} (h : ∀ a ∈ A, σ a ∈ B)
    (hc : A.card = B.card) (v : V) : σ.symm v ∈ A ↔ v ∈ B := by
  have h1 : A.map σ.toEmbedding = B := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hc])
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    exact h a ha
  rw [← h1, Finset.mem_map_equiv]

end

section
variable {n : ℕ} {f : SimpleGraph (Fin n) → Bool} {ρ : Restriction (SimpleGraph (Fin n))}
  {S : Finset (Fin n)}

theorem split_transport (hρ : IsOrdinary f ρ S) {A A' : Finset (Fin n)} (hA : A ⊆ S) (hA' : A' ⊆ S)
    (hc : A.card = A'.card) (s : Bool) :
    (ρ.Accepts f s (twoCliques A (S \ A)) → ρ.Accepts f s (twoCliques A' (S \ A'))) ∧
      (ρ.Accepts f s (biclique A (S \ A)) → ρ.Accepts f s (biclique A' (S \ A'))) := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_into hA hA' hc.le
  have h3 := symm_mem_of_card h2 hc
  have h4 : ∀ v, σ.symm v ∈ S \ A ↔ v ∈ S \ A' := fun v => by
    rw [Finset.mem_sdiff, Finset.mem_sdiff, h3, symm_mem_iff h1 (Or.inl subset_rfl)]
  have hp := inter_iff.1 hρ.interchangeable σ h1
  constructor <;> intro h <;> have h5 := hp.accepts h
  · convert h5 using 1
    ext u v
    rw [gmap_adj, twoCliques_adj, twoCliques_adj]
    simp only [h3, h4, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  · convert h5 using 1
    ext u v
    rw [gmap_adj, biclique_adj, biclique_adj]
    simp only [h3, h4, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem sdiff_twoCliques (hfree : ρ.free = completeOn S) {A : Finset (Fin n)} (hA : A ⊆ S) :
    ρ.free \ twoCliques A (S \ A) = biclique A (S \ A) := by
  rw [hfree]; ext u v
  rw [SimpleGraph.sdiff_adj, completeOn_adj, twoCliques_adj, biclique_adj]
  simp only [Finset.mem_sdiff]
  have := @hA u; have := @hA v
  tauto

theorem sdiff_biclique (hfree : ρ.free = completeOn S) {A : Finset (Fin n)} (hA : A ⊆ S) :
    ρ.free \ biclique A (S \ A) = twoCliques A (S \ A) := by
  rw [← sdiff_twoCliques hfree hA, sdiff_sdiff_eq_self]
  rw [hfree]; intro u v
  rw [completeOn_adj, twoCliques_adj]
  simp only [Finset.mem_sdiff]
  have := @hA u; have := @hA v
  tauto

/-- From the statement of Lemma 7 for the clique template: small covers in an ordinary restriction. -/
theorem cover_ordinary (hρ : IsOrdinary f ρ S) (hm : Monotone f) (hne : ρ.Nonconstant f)
    (h7 : ∀ (Λ : SimpleGraph (Fin n)) (fill : Bool), IsTemplate S Λ →
      (ρ.narrow Λ fill).Nonconstant f → ∀ s : Bool, ∃ X : SimpleGraph (Fin n),
        (ρ.narrow Λ fill).Accepts f s X ∧
          ∃ K : Finset (Fin n), X.IsVertexCover K ∧ K.card < cutoff n) (s : Bool) :
    ∃ X, ρ.Accepts f s X ∧ ∃ K : Finset (Fin n), X.IsVertexCover K ∧ K.card < cutoff n := by
  have e : ρ.free ⊓ completeOn S = ρ.free := by rw [hρ.free_eq, inf_idem]
  have h1 : (ρ.narrow (completeOn S) (!s)).Nonconstant f := by
    rw [nonconstant_iff hm s, narrow_free, narrow_accepts_empty le_rfl, narrow_accepts_empty bot_le, e]
    exact (nonconstant_iff hm s).1 hne
  obtain ⟨X, hX, K, hK⟩ := h7 (completeOn S) (!s) (Or.inl rfl) h1 s
  exact ⟨X, (narrow_accepts_empty hX.1).1 hX, K, hK⟩

end
end RandAKR.Aux

open RandAKR

theorem solution (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
        α * n ≤ S.card → ρ.Nonconstant f →
        ∀ s : Bool, IsStrong f ρ S s →
          (∀ P, ρ.Accepts f (!s) P → P.edgeSet.ncard ≤ 3 * graphR f →
            ∀ X ⊆ S, X.card = cutoff n → (closedNbhd P X).ncard ≤ S.card / 2 →
              ({v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)}.ncard : ℝ) ≤ ε * n) ∧
          ∀ A ⊆ S, cutoff n ≤ A.card → A.card ≤ S.card / 2 →
            ¬ ρ.Accepts f (!s) (twoCliques A (S \ A)) := by
  classical
  -- the first part, for every tolerance
  have main : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
        α * n ≤ S.card → ρ.Nonconstant f → ∀ s : Bool, IsStrong f ρ S s →
          ∀ P, ρ.Accepts f (!s) P → P.edgeSet.ncard ≤ 3 * graphR f →
            ∀ X ⊆ S, X.card = cutoff n → (closedNbhd P X).ncard ≤ S.card / 2 →
              ({v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)}.ncard : ℝ) ≤ ε * n := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, n₁, h7⟩ := lemma_7 α hα
    obtain ⟨δ₂, hδ₂, n₂, h8⟩ := lemma_8 α hα
    obtain ⟨n₃, hn₃⟩ := Aux.sqrt_small (c := 20) (ε := min α ε) (by norm_num) (lt_min hα hε)
    set δ₃ := α * ε / 200 with hδ₃
    have hδ₃0 : 0 < δ₃ := by positivity
    refine ⟨min (min δ₁ δ₂) δ₃, by positivity, max (max n₁ n₂) (max n₃ 1),
      fun n hn f hf ρ S hρ hS hne s hstr P hP hPc X hXS hXc hNX => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hn
    obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hf1 : IsLowCost δ₁ f := ⟨hf.property, hf.monotone, hf.nontrivial,
      hf.cost.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hpos)⟩
    have hf2 : IsLowCost δ₂ f := ⟨hf.property, hf.monotone, hf.nontrivial,
      hf.cost.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hpos)⟩
    have hT : (graphR f : ℝ) ≤ δ₃ * (n * Real.sqrt n) := by
      rw [← Aux.rpow_three_halves]
      exact hf.cost.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos)
    have hm := hf.monotone
    obtain ⟨hd1, hd2, hd3⟩ := Aux.cutoff_bounds hn4
    have hbig0 := hn₃ n hn3
    set q := Real.sqrt n with hq
    have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn4)
    have hqq : q * q = n := Real.mul_self_sqrt (by positivity)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn4
    have hbigα : 20 * q ≤ α * n := hbig0.trans (by gcongr; exact min_le_left _ _)
    have hbigε : 20 * q ≤ ε * n := hbig0.trans (by gcongr; exact min_le_right _ _)
    by_contra hfar
    push Not at hfar
    set F := S.filter fun v => v ∉ closedNbhd P (closedNbhd P X) with hF
    have hFc : ε * n < F.card := by
      rwa [show {v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)} = (F : Set (Fin n)) by ext; simp [hF],
        Set.ncard_coe_finset] at hfar
    -- few far vertices of large degree
    set D : ℝ := 12 * δ₃ * q / ε with hD
    have hD0 : 0 < D := by positivity
    set G := F.filter fun v => ((P.neighborSet v).ncard : ℝ) ≤ D with hG
    have hGc : cutoff n ≤ G.card := by
      have h1 : ((F.filter fun v => ¬ ((P.neighborSet v).ncard : ℝ) ≤ D).card : ℝ) * D ≤
          2 * P.edgeSet.ncard := by
        rw [← nsmul_eq_mul]
        refine (Finset.card_nsmul_le_sum _ (fun v => ((P.neighborSet v).ncard : ℝ)) _
          fun v hv => (not_le.1 (Finset.mem_filter.1 hv).2).le).trans ?_
        exact_mod_cast Aux.sum_deg_le P _
      have h2 : (P.edgeSet.ncard : ℝ) ≤ 3 * graphR f := by exact_mod_cast hPc
      have h3 : ((F.filter fun v => ¬ ((P.neighborSet v).ncard : ℝ) ≤ D).card : ℝ) ≤ ε / 2 * n := by
        refine le_of_mul_le_mul_right ?_ hD0
        have : ε / 2 * n * D = 6 * (δ₃ * (n * q)) := by rw [hD]; field_simp; ring
        rw [this]; linarith
      have h4 := Finset.card_filter_add_card_filter_not (s := F)
        fun v => ((P.neighborSet v).ncard : ℝ) ≤ D
      have h5 : (F.card : ℝ) = G.card +
          (F.filter fun v => ¬ ((P.neighborSet v).ncard : ℝ) ≤ D).card := by exact_mod_cast h4.symm
      have h6 : (cutoff n : ℝ) ≤ G.card := by linarith
      exact_mod_cast h6
    obtain ⟨Y, hYG, hYc⟩ := Finset.exists_subset_card_eq hGc
    have hYF : ∀ y ∈ Y, y ∈ S ∧ y ∉ closedNbhd P (closedNbhd P X) := fun y hy =>
      Finset.mem_filter.1 (Finset.mem_filter.1 (hYG hy)).1
    have hPS : ∀ u v, P.Adj u v → u ∈ S ∧ v ∈ S := fun u v h => by
      have := hP.1 h; rw [hρ.free_eq] at this; exact this.2
    set NX := (closedNbhd P X).toFinset with hNXdef
    set NY := Y ∪ Y.biUnion fun y => (P.neighborSet y).toFinset with hNYdef
    have hNXc : NX.card ≤ S.card / 2 := by rwa [hNXdef, ← Set.ncard_eq_toFinset_card']
    have hNYc : 2 * NY.card ≤ S.card := by
      have h1 : (NY.card : ℝ) ≤ cutoff n + cutoff n * D := by
        have h2 : NY.card ≤ Y.card + ∑ y ∈ Y, (P.neighborSet y).toFinset.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
        have h3 : (NY.card : ℝ) ≤ Y.card + ∑ y ∈ Y, ((P.neighborSet y).toFinset.card : ℝ) := by
          exact_mod_cast h2
        have h4 : ∑ y ∈ Y, ((P.neighborSet y).toFinset.card : ℝ) ≤ Y.card • D := by
          refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
          rw [← Set.ncard_eq_toFinset_card']
          exact (Finset.mem_filter.1 (hYG hy)).2
        rw [nsmul_eq_mul, hYc] at h4
        rw [hYc] at h3; linarith
      have h2 : (cutoff n : ℝ) * D ≤ α * n / 8 := by
        calc (cutoff n : ℝ) * D ≤ 2 * q * D := by gcongr
          _ = 24 * δ₃ * (q * q) / ε := by rw [hD]; ring
          _ = 24 / 200 * (α * n) := by rw [hqq, hδ₃]; field_simp
          _ ≤ _ := by nlinarith
      have h3 : (2 * NY.card : ℝ) ≤ S.card := by linarith
      exact_mod_cast h3
    have hNXS : NX ⊆ S := by
      intro v hv
      rw [hNXdef, Set.mem_toFinset] at hv
      rcases hv with hv | ⟨x, -, hx⟩
      · exact hXS hv
      · exact (hPS _ _ hx).2
    have hdisj : ∀ v ∈ NX, v ∉ NY := by
      intro v hv hv'
      rw [hNXdef, Set.mem_toFinset] at hv
      rcases Finset.mem_union.1 hv' with h | h
      · exact (hYF v h).2 (Or.inl hv)
      · obtain ⟨y, hy, hyv⟩ := Finset.mem_biUnion.1 h
        rw [Set.mem_toFinset] at hyv
        exact (hYF y hy).2 (Or.inr ⟨v, hv, SimpleGraph.Adj.symm hyv⟩)
    obtain ⟨A, hNXA, hAS, hAc⟩ := Finset.exists_subsuperset_card_eq (s := NX) (t := S \ NY)
      (n := S.card / 2) (fun v hv => Finset.mem_sdiff.2 ⟨hNXS hv, hdisj v hv⟩) hNXc
      (by have := Finset.le_card_sdiff NY S; omega)
    have hAS' : A ⊆ S := hAS.trans Finset.sdiff_subset
    have hAY : ∀ v ∈ A, v ∉ NY := fun v hv => (Finset.mem_sdiff.1 (hAS hv)).2
    have hBc := Finset.card_sdiff_of_subset hAS'
    set Λ := biclique A (S \ A) with hΛ
    have hBacc : ρ.Accepts f s Λ := (hstr A hAS' hAc).2
    have hnc : (ρ.narrow Λ (!s)).Nonconstant f := by
      rw [Aux.nonconstant_iff hm s, Aux.narrow_free, Aux.narrow_accepts_empty le_rfl,
        Aux.narrow_accepts_empty bot_le, inf_eq_right.2 hBacc.1]
      refine ⟨hBacc, (h8 n hn2 f hf2 ρ S hρ hS hne s).2 ⊥ bot_le fun v => ?_⟩
      simp
    obtain ⟨Z, hZ, K, hK, hKc⟩ := h7 n hn1 f hf1 ρ S hρ hS Λ (!s)
      (Or.inr ⟨A, S \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS', by omega, by omega,
        Or.inr rfl⟩) hnc s
    have hZρ := (Aux.narrow_accepts_empty hZ.1).1 hZ
    have hZΛ : Z ≤ Λ := hZ.1.trans inf_le_right
    have hXA : X ⊆ A := fun x hx => hNXA (by rw [hNXdef, Set.mem_toFinset]; exact Or.inl hx)
    have hYB : Y ⊆ S \ A := fun y hy => Finset.mem_sdiff.2 ⟨(hYF y hy).1, fun h =>
      hAY y h (Finset.mem_union_left _ hy)⟩
    obtain ⟨σ₁, h1, h1'⟩ := Aux.exists_perm_into (S := A) (A := K ∩ A) (T := X)
      Finset.inter_subset_right hXA
      ((Finset.card_le_card Finset.inter_subset_left).trans (by omega))
    obtain ⟨σ₂, h2, h2'⟩ := Aux.exists_perm_into (S := S \ A) (A := K ∩ (S \ A)) (T := Y)
      Finset.inter_subset_right hYB
      ((Finset.card_le_card Finset.inter_subset_left).trans (by omega))
    have hAB : Disjoint A (S \ A) := Finset.disjoint_sdiff
    have hp := (Aux.inter_iff.1 (Aux.Interchangeable.mono' hρ.interchangeable hAS') σ₁ h1).trans
      (Aux.inter_iff.1 (Aux.Interchangeable.mono' hρ.interchangeable Finset.sdiff_subset) σ₂ h2)
    have hacc := hp.accepts hZρ
    have hle : (Aux.gmap σ₁).trans (Aux.gmap σ₂) Z ≤ Λ := by
      have e1 : Aux.gmap σ₁ Λ = Λ := Aux.gmap_biclique h1 (Or.inl subset_rfl) (Or.inr hAB)
      have e2 : Aux.gmap σ₂ Λ = Λ := Aux.gmap_biclique h2 (Or.inr hAB.symm) (Or.inl subset_rfl)
      have := ((Aux.gmap σ₁).trans (Aux.gmap σ₂)).monotone hZΛ
      rwa [OrderIso.trans_apply, OrderIso.trans_apply, e1, e2] at this
    refine Aux.nonpacking hm hacc hP ?_
    rw [disjoint_iff_inf_le]
    rintro u v ⟨huv, hPuv⟩
    have hcross := hle huv
    rw [OrderIso.trans_apply, Aux.gmap_adj, Aux.gmap_adj] at huv
    -- an endpoint in the moved cover lies in `X` or in `Y`
    have mv : ∀ w, w ∈ S → σ₁.symm (σ₂.symm w) ∈ K → (w ∈ A ∧ w ∈ X) ∨ (w ∈ S \ A ∧ w ∈ Y) := by
      intro w hwS hw
      by_cases hwA : w ∈ A
      · left
        have e : σ₂.symm w = w := by
          rw [Equiv.symm_apply_eq, h2 w (Finset.disjoint_left.1 hAB hwA)]
        rw [e] at hw
        have h3 : σ₁.symm w ∈ A := (Aux.symm_mem_iff h1 (Or.inl subset_rfl) w).2 hwA
        have := h1' _ (Finset.mem_inter.2 ⟨hw, h3⟩)
        rw [Equiv.apply_symm_apply] at this
        exact ⟨hwA, this⟩
      · right
        have hwB : w ∈ S \ A := Finset.mem_sdiff.2 ⟨hwS, hwA⟩
        have h3 : σ₂.symm w ∈ S \ A := (Aux.symm_mem_iff h2 (Or.inl subset_rfl) w).2 hwB
        have e : σ₁.symm (σ₂.symm w) = σ₂.symm w := by
          rw [Equiv.symm_apply_eq, h1 _ (Finset.disjoint_right.1 hAB h3)]
        rw [e] at hw
        have := h2' _ (Finset.mem_inter.2 ⟨hw, h3⟩)
        rw [Equiv.apply_symm_apply] at this
        exact ⟨hwB, this⟩
    have core : ∀ u v, P.Adj u v → Λ.Adj u v → σ₁.symm (σ₂.symm u) ∈ K → False := by
      intro u v hP' hcr hu
      rw [hΛ, Aux.biclique_adj] at hcr
      rcases mv u (hPS _ _ hP').1 hu with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h5 : v ∈ A := hNXA (by rw [hNXdef, Set.mem_toFinset]; exact Or.inr ⟨u, h4, hP'⟩)
        rcases hcr.2 with ⟨-, h6⟩ | ⟨h6, -⟩
        · exact (Finset.mem_sdiff.1 h6).2 h5
        · exact (Finset.mem_sdiff.1 h6).2 h3
      · have h5 : v ∈ NY := Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, h4, by
          rw [Set.mem_toFinset]; exact hP'⟩)
        rcases hcr.2 with ⟨h6, -⟩ | ⟨-, h6⟩
        · exact (Finset.mem_sdiff.1 h3).2 h6
        · exact hAY v h6 h5
    rcases hK huv with h | h
    · exact core u v hPuv hcross (by simpa using h)
    · exact core v u hPuv.symm hcross.symm (by simpa using h)
  obtain ⟨δ₁, hδ₁, n₁, m1⟩ := main ε hε
  obtain ⟨δ₂, hδ₂, n₂, m2⟩ := main (α / 4) (by positivity)
  refine ⟨min δ₁ δ₂, by positivity, max (max n₁ n₂) 1, fun n hn f hf ρ S hρ hS hne s hstr => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hf1 : IsLowCost δ₁ f := ⟨hf.property, hf.monotone, hf.nontrivial,
    hf.cost.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos)⟩
  have hf2 : IsLowCost δ₂ f := ⟨hf.property, hf.monotone, hf.nontrivial,
    hf.cost.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos)⟩
  refine ⟨m1 n hn1 f hf1 ρ S hρ hS hne s hstr, fun A hA hdA hAc hacc => ?_⟩
  obtain ⟨P, hPle, hP⟩ := Aux.exists_minterm hacc
  obtain ⟨X, hXA, hXc⟩ := Finset.exists_subset_card_eq hdA
  have hPA : ∀ u v, P.Adj u v → u ∈ A → v ∈ A := by
    intro u v h hu
    have := hPle h
    rw [Aux.twoCliques_adj] at this
    rcases this.2 with h1 | h1
    · exact h1.2
    · exact absurd hu (Finset.mem_sdiff.1 h1.1).2
  have hN1 : closedNbhd P X ⊆ A := by
    rintro v (hv | ⟨x, hx, hxv⟩)
    · exact hXA hv
    · exact hPA x v hxv (hXA hx)
  have hN2 : closedNbhd P (closedNbhd P X) ⊆ A := by
    rintro v (hv | ⟨x, hx, hxv⟩)
    · exact hN1 hv
    · exact hPA x v hxv (hN1 hx)
  have h1 := m2 n hn2 f hf2 ρ S hρ hS hne s hstr P hP.1 (Aux.gminterm_card hP) X (hXA.trans hA) hXc
    ((Set.ncard_le_ncard hN1 (Set.toFinite _)).trans (by rwa [Set.ncard_coe_finset]))
  have h2 : (S \ A).card ≤ {v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)
    have := Finset.mem_sdiff.1 (Finset.mem_coe.1 hv)
    exact ⟨this.1, fun h => this.2 (hN2 h)⟩
  have h3 := Finset.card_sdiff_of_subset hA
  have h4 : (S.card : ℝ) ≤ 2 * (S \ A).card := by exact_mod_cast (by omega)
  have h5 : ((S \ A).card : ℝ) ≤ {v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)}.ncard := by
    exact_mod_cast h2
  have h6 : (0 : ℝ) < α * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn3
    positivity
  linarith
