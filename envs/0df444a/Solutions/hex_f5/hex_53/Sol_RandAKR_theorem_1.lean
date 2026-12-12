-- Prove2me | solution 1 for RandAKR.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T09:30:26.051278+00:00
-- url     : https://prove2.me/submissions/fa3f75bb-8497-4d9c-974c-4e6ffae9a5ba

import Mathlib
import Definitions.hex_1e.hex_78.Def_RandAKR_CliqueChain
import Theorems.hex_0b.hex_29.Thm_RandAKR_lemma_8
import Theorems.hex_6e.hex_4c.Thm_RandAKR_section_5_chain
import Theorems.hex_d4.hex_ea.Thm_RandAKR_lemma_11
import Theorems.hex_9b.hex_da.Thm_RandAKR_lemma_12
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph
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

/-! ### Numerics -/

theorem g2_rpow (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg _) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem g2_sqrt_le_cutoff (n : ℕ) : Real.sqrt n ≤ cutoff n := Nat.le_ceil _

theorem g2_cutoff_le (n : ℕ) : (cutoff n : ℝ) ≤ Real.sqrt n + 1 :=
  (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le

theorem g2_sq (n : ℕ) : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem g2_sqrt_ge {n k : ℕ} (h : k * k ≤ n) : (k : ℝ) ≤ Real.sqrt n := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]; exact_mod_cast h

/-! ### Graph facts -/
section G
variable {V : Type}

theorem g2_ordinary_of_const {f : SimpleGraph V → Bool} (hf : IsGraphProperty f)
    {ρ : Restriction (SimpleGraph V)} {S : Finset V} (hfree : ρ.free = completeOn S) (s : Bool)
    (hc : ∀ u, u ∉ S → ∀ v ∈ S, ∀ v' ∈ S,
      (ρ.background s).Adj u v → (ρ.background s).Adj u v') : IsOrdinary f ρ S := by
  refine ⟨hfree, inter_iff.2 fun σ hσ => ?_⟩
  have hσs : ∀ v, v ∉ S → σ.symm v = v := fun v hv => by
    rw [Equiv.symm_apply_eq, hσ v hv]
  have hσm : ∀ v, v ∈ S → σ.symm v ∈ S := fun v hv => by
    by_contra h
    have := hσ _ h
    rw [Equiv.apply_symm_apply] at this
    exact h (this ▸ hv)
  have h1 : gmap σ ρ.free = ρ.free := by
    rw [hfree]; ext u v
    rw [gmap_adj]
    have : ∀ v, σ.symm v ∈ S ↔ v ∈ S := fun v => ⟨fun h => by
      by_contra h'; rw [hσs v h'] at h; exact h' h, hσm v⟩
    simp [completeOn, this]
  have hd := disj_bg ρ s
  have hin : ∀ u v, u ∈ S → v ∈ S → ¬ (ρ.background s).Adj u v := fun u v hu hv h => by
    have := disjoint_iff_inf_le.mp hd (show (ρ.free ⊓ ρ.background s).Adj u v from
      ⟨by rw [hfree]; exact ⟨h.ne, hu, hv⟩, h⟩)
    exact this
  have h2 : gmap σ (ρ.background s) = ρ.background s := by
    ext u v
    rw [gmap_adj]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact iff_of_false (hin _ _ (hσm u hu) (hσm v hv)) (hin _ _ hu hv)
    · rw [hσs v hv]
      exact ⟨fun h => (hc v hv _ (hσm u hu) _ hu h.symm).symm,
        fun h => (hc v hv _ hu _ (hσm u hu) h.symm).symm⟩
    · rw [hσs u hu]
      exact ⟨fun h => hc u hu _ (hσm v hv) _ hv h, fun h => hc u hu _ hv _ (hσm v hv) h⟩
    · rw [hσs u hu, hσs v hv]
  have h3 : gmap σ ρ.fixed = ρ.fixed := by
    cases s
    · have e : ρ.fixed = (ρ.free ⊔ ρ.background false)ᶜ := bg_not ρ false
      rw [e, map_compl, map_sup, h1, h2]
    · exact h2
  exact Pres.of_fixed (isGraphProperty_gmap hf σ) h1 h3

theorem g2_completeOn_mono {S T : Finset V} (h : S ⊆ T) : completeOn S ≤ completeOn T :=
  fun _ _ ⟨a, b, c⟩ => ⟨a, h b, h c⟩

/-- Edge bound for minterms of `f` or its dual. -/
theorem g2_min_card [Finite V] {f : SimpleGraph V → Bool} {s : Bool} {M : SimpleGraph V}
    (hM : Minimal (fun G => signed f s G = true) M) : M.edgeSet.ncard ≤ 3 * graphR f := by
  let ρ : Restriction (SimpleGraph V) := ⟨⊤, ⊥, disjoint_bot_right⟩
  have hb : ρ.background s = ⊥ := by cases s <;> simp [Restriction.background, ρ]
  refine gminterm_card (ρ := ρ) (s := s) ⟨⟨le_top, by rw [hb, bot_sup_eq]; exact hM.prop⟩, ?_⟩
  intro Y hY hle
  exact hM.2 (by have := hY.2; rwa [hb, bot_sup_eq] at this) hle

open Classical in
theorem g2_degree_sum [Fintype V] (M : SimpleGraph V) :
    ∑ v, (Finset.univ.filter fun u => M.Adj v u).card = 2 * M.edgeSet.ncard := by
  have := M.sum_degrees_eq_twice_card_edges
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← this]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

open Classical in
/-- The embedding argument of Lemma 11. -/
theorem g2_embed [Fintype V] [DecidableEq V] {f : SimpleGraph V → Bool} (hm : Monotone f)
    {ρ : Restriction (SimpleGraph V)} {S : Finset V} (hρ : IsOrdinary f ρ S) {s : Bool}
    {A : Finset V} (hA : A ⊆ S) {P : SimpleGraph V} (hP : ρ.Accepts f s P)
    (hPA : P ≤ twoCliques A (S \ A)) {x : V} (hx : x ∈ A)
    (hrej : ¬ ρ.Accepts f s (twoCliques (A.erase x) (S \ A.erase x))) :
    (S.card - A.card + 1) * (A.card - {z | z ∈ A ∧ P.Adj x z}.ncard) ≤ 3 * graphR f := by
  rw [show {z | z ∈ A ∧ P.Adj x z} = ((A.filter fun z => P.Adj x z : Finset V) : Set V) by
    ext; simp, Set.ncard_coe_finset]
  set A' := A.erase x with hA'
  have hA'S : A' ⊆ S := (Finset.erase_subset _ _).trans hA
  have hfree := hρ.free_eq
  have hU : twoCliques A' (S \ A') ≤ ρ.free := by
    rw [hfree]
    exact sup_le (g2_completeOn_mono hA'S) (g2_completeOn_mono Finset.sdiff_subset)
  obtain ⟨H, hUH, hHf, hHn, hHm⟩ := exists_max_neg hU hrej
  set N := A.filter fun z => P.Adj x z with hN
  have hNA : N ⊆ A' := fun z hz => by
    rw [hN, Finset.mem_filter] at hz
    exact Finset.mem_erase.2 ⟨hz.2.ne.symm, hz.1⟩
  have hfew : ∀ y ∈ S \ A', (A'.filter fun z => H.Adj y z).card < N.card := by
    intro y hy
    by_contra hcon
    push Not at hcon
    rw [Finset.mem_sdiff] at hy
    obtain ⟨σ, h1, h2⟩ := exists_perm_into hNA (Finset.filter_subset _ _) hcon
    have hxA' : x ∉ A' := Finset.notMem_erase _ _
    have hσA : ∀ v ∈ A', σ v ∈ A' := fun v hv => by
      by_contra h
      have := σ.injective (h1 _ h)
      exact h (by rw [this]; exact hv)
    have hsw : ∀ v, v ∈ A' → Equiv.swap x y v = v := fun v hv =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hxA' (h ▸ hv)) (fun h => hy.2 (h ▸ hv))
    let τ := Equiv.swap x y * σ
    have hτ : ∀ v, v ∉ S → τ v = v := fun v hv => by
      change Equiv.swap x y (σ v) = v
      rw [h1 v (fun h => hv (hA'S h))]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hA hx)) (fun h => hv (h ▸ hy.1))
    have hacc := (inter_iff.1 hρ.interchangeable τ hτ).accepts hP
    apply hHn
    refine accepts_mono hm hacc ?_ hHf
    have hτA : ∀ v ∈ A', τ v = σ v := fun v hv => hsw _ (hσA v hv)
    have hτx : τ x = y := by
      change Equiv.swap x y (σ x) = y
      rw [h1 x hxA', Equiv.swap_apply_left]
    have hτB : ∀ v ∈ S \ A, τ v ∈ S \ A' := fun v hv => by
      rw [Finset.mem_sdiff] at hv
      have hvA' : v ∉ A' := fun h => hv.2 (Finset.mem_of_mem_erase h)
      change Equiv.swap x y (σ v) ∈ _
      rw [h1 v hvA', Equiv.swap_apply_def]
      split_ifs with a b
      · exact Finset.mem_sdiff.2 hy
      · exact Finset.mem_sdiff.2 ⟨hA hx, hxA'⟩
      · exact Finset.mem_sdiff.2 ⟨hv.1, hvA'⟩
    have main : ∀ u v, P.Adj u v → H.Adj (τ u) (τ v) := by
      intro u v huv
      have hne : τ u ≠ τ v := fun h => huv.ne (τ.injective h)
      rcases hPA huv with h | h
      · obtain ⟨-, hu, hv⟩ := h
        by_cases hux : u = x
        · subst hux
          have hvN : v ∈ N := Finset.mem_filter.2 ⟨hv, huv⟩
          rw [hτx, hτA v (hNA hvN)]
          exact (Finset.mem_filter.1 (h2 v hvN)).2
        · by_cases hvx : v = x
          · subst hvx
            have huN : u ∈ N := Finset.mem_filter.2 ⟨hu, huv.symm⟩
            rw [hτx, hτA u (hNA huN)]
            exact (Finset.mem_filter.1 (h2 u huN)).2.symm
          · have hu' : u ∈ A' := Finset.mem_erase.2 ⟨hux, hu⟩
            have hv' : v ∈ A' := Finset.mem_erase.2 ⟨hvx, hv⟩
            refine hUH (Or.inl ⟨hne, ?_, ?_⟩)
            · rw [hτA u hu']; exact hσA u hu'
            · rw [hτA v hv']; exact hσA v hv'
      · exact hUH (Or.inr ⟨hne, hτB u h.2.1, hτB v h.2.2⟩)
    intro u v huv
    rw [gmap_adj] at huv
    simpa using main _ _ huv
  -- count the missing pairs
  let T : Finset (V × V) := (S \ A').biUnion fun y =>
    (A'.filter fun z => ¬ H.Adj y z).image fun z => (y, z)
  have hT : ∀ j ∈ T, j.1 ∈ S \ A' ∧ j.2 ∈ A' ∧ ¬ H.Adj j.1 j.2 := by
    intro j hj
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hj
    obtain ⟨y, hy, z, hz, rfl⟩ := hj
    exact ⟨hy, hz⟩
  have hAc : A'.card + 1 = A.card := Finset.card_erase_add_one hx
  have hTc : (S.card - A.card + 1) * (A.card - N.card) ≤ T.card := by
    rw [Finset.card_biUnion]
    · have hSc : (S \ A').card = S.card - A.card + 1 := by
        rw [Finset.card_sdiff_of_subset hA'S]
        have := Finset.card_le_card hA
        omega
      rw [← hSc, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)]
      have := Finset.card_filter_add_card_filter_not (s := A') fun z => H.Adj y z
      have := hfew y hy
      omega
    · intro u _ u' _ huu'
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_image] at hj hj'
      obtain ⟨v, -, rfl⟩ := hj
      obtain ⟨v', -, h⟩ := hj'
      exact huu' (Prod.ext_iff.1 h).1.symm
  refine hTc.trans (le_trans ?_ (gminterm_card hHm))
  have hinj : Set.InjOn (fun j : V × V => s(j.1, j.2)) T := by
    intro j hj j' hj' h
    have a := hT j hj; have b := hT j' hj'
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ b.2.1) (Finset.mem_sdiff.1 a.1).2
  rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨j, hj, rfl⟩
  have a := hT j hj
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, hfree]
  exact ⟨⟨fun h => (Finset.mem_sdiff.1 a.1).2 (h ▸ a.2.1), (Finset.mem_sdiff.1 a.1).1,
    hA'S a.2.1⟩, a.2.2⟩

end G

theorem g2_first {m : ℕ} {P : Fin m → Prop} (h : ∃ j, P j) : ∃ j, P j ∧ ∀ k < j, ¬ P k := by
  classical
  obtain ⟨j, hj⟩ := h
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h' : ∃ k < j, P k
    · obtain ⟨k, hk, hp⟩ := h'; exact ih k hk hp
    · push Not at h'; exact ⟨j, hj, h'⟩

/-! ### Chains -/
section Chain
variable {n : ℕ} {C : CliqueSeq n}

theorem g2_memrem {k : ℕ} {v : Fin n} :
    v ∈ C.rem k ↔ ∀ j : Fin C.m, (j : ℕ) < k → v ∉ C.block j := by simp [CliqueSeq.rem]

theorem g2_rem_anti {i j : ℕ} (h : i ≤ j) : C.rem j ⊆ C.rem i := fun v hv =>
  g2_memrem.2 fun k hk => g2_memrem.1 hv k (hk.trans_le h)

theorem g2_rem_zero : C.rem 0 = Finset.univ := by ext v; simp [g2_memrem]

theorem g2_notMem_rem {j : Fin C.m} {k : ℕ} (h : (j : ℕ) < k) {v : Fin n} (hv : v ∈ C.block j) :
    v ∉ C.rem k := fun h' => g2_memrem.1 h' j h hv

variable (hs : ∀ i : Fin C.m, C.block i ⊆ C.rem i)
include hs

theorem g2_rem_succ (i : Fin C.m) : C.rem (i + 1) = C.rem i \ C.block i := by
  ext v
  rw [Finset.mem_sdiff]
  constructor
  · intro h; exact ⟨g2_rem_anti (Nat.le_succ _) h, fun h' => g2_notMem_rem (Nat.lt_succ_self _) h' h⟩
  · rintro ⟨h, h'⟩
    refine g2_memrem.2 fun k hk => ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with h1 | h1
    · exact g2_memrem.1 h k h1
    · rw [Fin.ext h1]; exact h'

theorem g2_uniq {j k : Fin C.m} {v : Fin n} (hj : v ∈ C.block j) (hk : v ∈ C.block k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact absurd (hs k hk) (g2_notMem_rem h hj)
  · exact h
  · exact absurd (hs j hj) (g2_notMem_rem h hk)

/-- A later block lies in the remainder. -/
theorem g2_later {j k : Fin C.m} (h : j < k) {v : Fin n} (hv : v ∈ C.block k) :
    v ∈ C.rem (j + 1) := g2_rem_anti (Nat.succ_le_of_lt h) (hs k hv)

theorem g2_cases (i : ℕ) (v : Fin n) : v ∈ C.rem i ∨ ∃ j : Fin C.m, (j : ℕ) < i ∧ v ∈ C.block j := by
  by_contra h
  push Not at h
  exact h.1 (g2_memrem.2 h.2)

end Chain

/-- For a pair in the fixed part, `first` index and its adjacency on either sign. -/
structure g2_Eval {n : ℕ} (C : CliqueSeq n) (i : ℕ) (s : Bool) (G : SimpleGraph (Fin n)) : Prop where
  cross : ∀ j : Fin C.m, (j : ℕ) < i → ∀ u ∈ C.block j, ∀ v ∈ C.rem (j + 1),
    (G.Adj u v ↔ C.sign j ≠ s)
  inner : ∀ j : Fin C.m, (j : ℕ) < i → ∀ u ∈ C.block j, ∀ v ∈ C.block j, u ≠ v →
    (G.Adj u v ↔ C.sign j = s)

section Chain
variable {n : ℕ} {C : CliqueSeq n} (hs : ∀ i : Fin C.m, C.block i ⊆ C.rem i)
include hs

theorem g2_eval_fixed (i : ℕ) : g2_Eval C i true (C.fixedGraph i) := by
  constructor
  · intro j hj u hu v hv
    have hne : u ≠ v := fun h => g2_notMem_rem (Nat.lt_succ_self _) hu (h ▸ hv)
    constructor
    · rintro ⟨-, k, hk, h⟩
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · have := g2_uniq hs hu h2; subst this
        exact absurd hv (g2_notMem_rem (Nat.lt_succ_self _) h3)
      · have := g2_uniq hs hu h2; subst this; rw [h1]; decide
      · exfalso
        have a : ¬ (j : ℕ) < k + 1 := fun h => g2_notMem_rem h hu h2
        have b : ¬ (k : ℕ) < j + 1 := fun h => g2_notMem_rem h h3 hv
        omega
    · intro h
      exact ⟨hne, j, hj, Or.inr ⟨by simpa using h, Or.inl ⟨hu, hv⟩⟩⟩
  · intro j hj u hu v hv hne
    constructor
    · rintro ⟨-, k, hk, h⟩
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · have := g2_uniq hs hu h2; subst this; exact h1
      · have := g2_uniq hs hu h2; subst this
        exact absurd h3 (g2_notMem_rem (Nat.lt_succ_self _) hv)
      · have := g2_uniq hs hv h3; subst this
        exact absurd h2 (g2_notMem_rem (Nat.lt_succ_self _) hu)
    · intro h; exact ⟨hne, j, hj, Or.inl ⟨h, hu, hv⟩⟩

/-- The background of the chain restriction on either sign. -/
theorem g2_eval (i : ℕ) (s : Bool) : g2_Eval C i s ((C.restriction i).background s) := by
  cases s
  · have h := g2_eval_fixed hs i
    have hr : ∀ j : Fin C.m, (j : ℕ) < i → ∀ u ∈ C.block j, ∀ v, u ≠ v →
        (((C.restriction i).background false).Adj u v ↔ ¬ (C.fixedGraph i).Adj u v) := by
      intro j hj u hu v hne
      change (completeOn (C.rem i) ⊔ C.fixedGraph i)ᶜ.Adj u v ↔ _
      rw [SimpleGraph.compl_adj, SimpleGraph.sup_adj]
      have : ¬ (completeOn (C.rem i)).Adj u v := fun h => g2_notMem_rem hj hu h.2.1
      simp [hne, this]
    constructor
    · intro j hj u hu v hv
      have hne : u ≠ v := fun h => g2_notMem_rem (Nat.lt_succ_self _) hu (h ▸ hv)
      rw [hr j hj u hu v hne, h.cross j hj u hu v hv]; simp
    · intro j hj u hu v hv hne
      rw [hr j hj u hu v hne, h.inner j hj u hu v hv hne]; simp
  · exact g2_eval_fixed hs i

theorem g2_bg_rem (i : ℕ) (s : Bool) {u v : Fin n} (hu : u ∈ C.rem i) (hv : v ∈ C.rem i) :
    ¬ ((C.restriction i).background s).Adj u v := fun h =>
  (disjoint_iff_inf_le.mp (disj_bg (C.restriction i) s))
    (show ((C.restriction i).free ⊓ (C.restriction i).background s).Adj u v from
      ⟨⟨h.ne, hu, hv⟩, h⟩)

/-- Trichotomy of pairs. -/
theorem g2_pair (i : ℕ) {u v : Fin n} :
    (u ∈ C.rem i ∧ v ∈ C.rem i) ∨ ∃ j : Fin C.m, (j : ℕ) < i ∧
      ((u ∈ C.block j ∧ v ∈ C.block j) ∨ (u ∈ C.block j ∧ v ∈ C.rem (j + 1)) ∨
        (v ∈ C.block j ∧ u ∈ C.rem (j + 1))) := by
  rcases g2_cases hs i u with hu | ⟨j, hj, hu⟩ <;> rcases g2_cases hs i v with hv | ⟨k, hk, hv⟩
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨k, hk, Or.inr (Or.inr ⟨hv, g2_rem_anti hk hu⟩)⟩
  · exact Or.inr ⟨j, hj, Or.inr (Or.inl ⟨hu, g2_rem_anti hj hv⟩)⟩
  · rcases lt_trichotomy j k with h | h | h
    · exact Or.inr ⟨j, hj, Or.inr (Or.inl ⟨hu, g2_later hs h hv⟩)⟩
    · subst h; exact Or.inr ⟨j, hj, Or.inl ⟨hu, hv⟩⟩
    · exact Or.inr ⟨k, hk, Or.inr (Or.inr ⟨hv, g2_later hs h hu⟩)⟩

theorem g2_eval_unique {i : ℕ} {s : Bool} {G H : SimpleGraph (Fin n)} (hG : g2_Eval C i s G)
    (hH : g2_Eval C i s H) {u v : Fin n} (h : G.Adj u v) (hne : ¬ (u ∈ C.rem i ∧ v ∈ C.rem i)) :
    H.Adj u v := by
  rcases g2_pair hs i (u := u) (v := v) with h' | ⟨j, hj, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩
  · exact absurd h' hne
  · rw [hH.inner j hj u a v b h.ne]; exact (hG.inner j hj u a v b h.ne).1 h
  · rw [hH.cross j hj u a v b]; exact (hG.cross j hj u a v b).1 h
  · rw [SimpleGraph.adj_comm, hH.cross j hj v a u b]; exact (hG.cross j hj v a u b).1 h.symm

/-- The completion at step `i` on the sign `s`: the remaining set is filled with a clique. -/
def g2_comp (C : CliqueSeq n) (i : ℕ) (s : Bool) : SimpleGraph (Fin n) :=
  (C.restriction i).background s ⊔ completeOn (C.rem i)

theorem g2_comp_eval (i : ℕ) (s : Bool) : g2_Eval C i s (g2_comp C i s) := by
  have h := g2_eval hs i s
  have key : ∀ j : Fin C.m, (j : ℕ) < i → ∀ u ∈ C.block j, ∀ v,
      ((g2_comp C i s).Adj u v ↔ ((C.restriction i).background s).Adj u v) := by
    intro j hj u hu v
    unfold g2_comp
    rw [SimpleGraph.sup_adj, or_iff_left]
    exact fun h => g2_notMem_rem hj hu h.2.1
  constructor
  · intro j hj u hu v hv; rw [key j hj u hu]; exact h.cross j hj u hu v hv
  · intro j hj u hu v hv hne; rw [key j hj u hu]; exact h.inner j hj u hu v hv hne

theorem g2_eval_mono {i j : ℕ} (hij : i ≤ j) {s : Bool} {G : SimpleGraph (Fin n)}
    (h : g2_Eval C j s G) : g2_Eval C i s G :=
  ⟨fun k hk => h.cross k (hk.trans_le hij), fun k hk => h.inner k (hk.trans_le hij)⟩

theorem g2_comp_anti {i j : ℕ} (hij : i ≤ j) (s : Bool) : g2_comp C j s ≤ g2_comp C i s := by
  intro u v h
  by_cases h' : u ∈ C.rem i ∧ v ∈ C.rem i
  · exact Or.inr ⟨h.ne, h'⟩
  · exact g2_eval_unique hs (g2_eval_mono hs hij (g2_comp_eval hs j s)) (g2_comp_eval hs i s) h h'

theorem g2_bg_mono {i j : ℕ} (hij : i ≤ j) (s : Bool) :
    (C.restriction i).background s ≤ (C.restriction j).background s := by
  intro u v h
  refine g2_eval_unique hs (g2_eval hs i s) (g2_eval_mono hs hij (g2_eval hs j s)) h ?_
  rintro ⟨hu, hv⟩
  exact g2_bg_rem hs i s hu hv h

theorem g2_ordinary {f : SimpleGraph (Fin n) → Bool} (hf : IsGraphProperty f) (i : ℕ) :
    IsOrdinary f (C.restriction i) (C.rem i) := by
  refine g2_ordinary_of_const hf rfl true ?_
  intro u hu v hv v' hv' h
  rcases g2_cases hs i u with hu' | ⟨j, hj, hu'⟩
  · exact absurd hu' hu
  · have e := g2_eval hs i true
    rw [e.cross j hj u hu' v' (g2_rem_anti hj hv')]
    exact (e.cross j hj u hu' v (g2_rem_anti hj hv)).1 h

end Chain

/-- Nonconstancy in terms of the function `signed f s`. -/
theorem g2_nonconst_iff {n : ℕ} {C : CliqueSeq n} {f : SimpleGraph (Fin n) → Bool} (hm : Monotone f)
    (i : ℕ) (s : Bool) : (C.restriction i).Nonconstant f ↔
      signed f s (g2_comp C i s) = true ∧ signed f s ((C.restriction i).background s) = false := by
  rw [nonconstant_iff hm s]
  unfold Restriction.Accepts g2_comp
  simp only [le_refl, true_and, bot_le, sup_bot_eq, Bool.not_eq_true]
  rfl

/-- The clause of Lemma 8, as a hypothesis. -/
def g2_H8 {n : ℕ} (f : SimpleGraph (Fin n) → Bool) : Prop :=
  ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
    (1 / 4 : ℝ) * n ≤ S.card → ρ.Nonconstant f → ∀ s : Bool,
      (∀ X, ρ.Accepts f s X → {v | v ∈ S ∧ ∀ u, ¬ X.Adj v u}.ncard < cutoff n) ∧
      ∀ X ≤ ρ.free, (∀ v, (X.neighborSet v).ncard ≤ cutoff n) → ¬ ρ.Accepts f s X

/-- Everything in `IsChain` except the stopping condition. -/
structure g2_Pre {n : ℕ} (C : CliqueSeq n) (f : SimpleGraph (Fin n) → Bool) : Prop where
  block_subset : ∀ i : Fin C.m, C.block i ⊆ C.rem i
  le_card : ∀ i : Fin C.m, cutoff n ≤ (C.block i).card
  card_le : ∀ i : Fin C.m, (C.block i).card ≤ (C.rem i).card / 2
  strong : ∀ i : Fin C.m, IsStrong f (C.restriction i) (C.rem i) (C.sign i)
  accepts : ∀ i : Fin C.m, (C.restriction i).Accepts f (C.sign i)
    (twoCliques (C.block i) (C.rem i \ C.block i))
  least : ∀ i : Fin C.m, ∀ A ⊆ C.rem i, cutoff n ≤ A.card → A.card < (C.block i).card →
    ¬ (C.restriction i).Accepts f (C.sign i) (twoCliques A (C.rem i \ A))
  continues : ∀ i : Fin C.m, 2 * (n - (C.rem i).card) < n

theorem g2_pre {n : ℕ} {C : CliqueSeq n} {f : SimpleGraph (Fin n) → Bool} (h : C.IsChain f) :
    g2_Pre C f :=
  ⟨h.block_subset, h.le_card, h.card_le, h.strong, h.accepts, h.least, h.continues⟩

section Pre
variable {n : ℕ} {C : CliqueSeq n} {f : SimpleGraph (Fin n) → Bool}

theorem g2_rem_card_le (i : ℕ) : (C.rem i).card ≤ n := by
  simpa using Finset.card_le_univ (C.rem i)

theorem g2_rem_ge (h : g2_Pre C f) {i : ℕ} (hi : i ≤ C.m) : n ≤ 4 * (C.rem i).card := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [g2_rem_zero]; simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    let j : Fin C.m := ⟨k, hi⟩
    have h1 := g2_rem_succ h.block_subset j
    have h2 := h.continues j
    have h3 := h.card_le j
    have h4 := Finset.card_sdiff_of_subset (h.block_subset j)
    rw [← h1] at h4
    have h5 := g2_rem_card_le (C := C) j
    simp only [j] at h1 h2 h3 h4 h5
    omega

theorem g2_nonconst (h : g2_Pre C f) (hf : IsGraphProperty f) (hm : Monotone f)
    (hn : IsNontrivial f) (h8 : g2_H8 f) (hd : 4 * cutoff n ≤ n) {i : ℕ} (hi : i ≤ C.m) :
    (C.restriction i).Nonconstant f := by
  have hs := h.block_subset
  induction i with
  | zero =>
    have e1 : (C.restriction 0).fixed = ⊥ := by
      ext u v; simp [CliqueSeq.restriction, CliqueSeq.fixedGraph]
    have e2 : (C.restriction 0).free = ⊤ := by
      ext u v; simp [CliqueSeq.restriction, completeOn, g2_rem_zero]
    obtain ⟨⟨X, hX⟩, Y, hY⟩ := hn
    exact ⟨⟨X, by simp [e2], by simpa [e1] using hX⟩, Y, by simp [e2], by simpa [e1] using hY⟩
  | succ k ih =>
    have ih := ih (by omega)
    let j : Fin C.m := ⟨k, hi⟩
    set σ := C.sign j with hσ
    rw [g2_nonconst_iff hm _ σ]
    have hrs : C.rem (k + 1) = C.rem k \ C.block j := g2_rem_succ hs j
    have hacc := h.accepts j
    have hle : 4 * (C.rem (k + 1)).card ≥ n := g2_rem_ge h hi
    have hle' : 4 * (C.rem k).card ≥ n := g2_rem_ge h (by omega)
    constructor
    · have h1 := hacc.2
      refine le_antisymm (Bool.le_true _) (h1 ▸ signed_mono hm σ ?_)
      refine sup_le ((g2_bg_mono hs (Nat.le_succ k) σ).trans le_sup_left) (sup_le ?_ ?_)
      · rintro u v ⟨hne, hu, hv⟩
        rw [(g2_comp_eval hs (k + 1) σ).inner j (Nat.lt_succ_self k) u hu v hv hne]
      · change completeOn (C.rem k \ C.block j) ≤ _
        rw [← hrs]; exact le_sup_right
    · have h8' := (h8 _ _ (g2_ordinary hs hf k) (by
        have : (n : ℝ) ≤ 4 * (C.rem k).card := by exact_mod_cast hle'
        linarith) ih σ).1 (completeOn (C.block j))
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have hlt := h8' ⟨g2_completeOn_mono (hs j), ?_⟩
      · have : (C.rem (k + 1)).card ≤ {v | v ∈ C.rem k ∧ ∀ u, ¬ (completeOn (C.block j)).Adj v u}.ncard := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          intro v hv
          exact ⟨g2_rem_anti (Nat.le_succ k) hv, fun u hu => g2_notMem_rem (Nat.lt_succ_self k) hu.2.1 hv⟩
        omega
      · refine le_antisymm (Bool.le_true _) (hc ▸ signed_mono hm σ ?_)
        intro u v huv
        have e := g2_eval hs (k + 1) σ
        by_cases h' : u ∈ C.rem k ∧ v ∈ C.rem k
        · right
          rcases g2_pair hs (k + 1) (u := u) (v := v) with h1 | ⟨l, hl, h1⟩
          · exact absurd huv (g2_bg_rem hs _ _ h1.1 h1.2)
          · have hlk : (l : ℕ) = k := by
              by_contra hne
              have hl' : (l : ℕ) < k := by omega
              rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
              · exact g2_notMem_rem hl' a h'.1
              · exact g2_notMem_rem hl' a h'.1
              · exact g2_notMem_rem hl' a h'.2
            have hlj : l = j := Fin.ext hlk
            subst hlj
            rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact ⟨huv.ne, a, b⟩
            · exact absurd rfl ((e.cross j hl u a v b).1 huv)
            · exact absurd rfl ((e.cross j hl v a u b).1 huv.symm)
        · exact Or.inl (g2_eval_unique hs (g2_eval_mono hs (Nat.le_succ k) e) (g2_eval hs k σ) huv h')

/-- A fixed minterm exists on each sign. -/
theorem g2_exists_minterm (hnc : (C.restriction C.m).Nonconstant f) (hm : Monotone f) (s : Bool) :
    ∃ M, C.IsFixedMinterm f s M := by
  have h := ((g2_nonconst_iff hm C.m s).1 hnc).1
  obtain ⟨M, hM, hmin⟩ := (Set.toFinite {Y | signed f s Y = true}).exists_le_minimal h
  exact ⟨M, hmin, hM⟩

/-- The trace of a fixed minterm is accepted whenever the background contains the fixed part of the
completion. -/
theorem g2_trace (hm : Monotone f) {s : Bool} {M : SimpleGraph (Fin n)}
    (hM : C.IsFixedMinterm f s M) (ρ : Restriction (SimpleGraph (Fin n)))
    (h : g2_comp C C.m s ≤ ρ.background s ⊔ ρ.free) : ρ.Accepts f s (M ⊓ ρ.free) := by
  refine ⟨inf_le_right, le_antisymm (Bool.le_true _) (hM.1.prop ▸ signed_mono hm s ?_)⟩
  intro u v huv
  rcases h (hM.2 huv) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨huv, h1⟩

end Pre
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

/-- Append one block. -/
def g2_snoc {n : ℕ} (C : CliqueSeq n) (A : Finset (Fin n)) (s : Bool) : CliqueSeq n where
  m := C.m + 1
  block := Fin.snoc (α := fun _ => Finset (Fin n)) C.block A
  sign := Fin.snoc (α := fun _ => Bool) C.sign s

section
variable {n : ℕ} {C : CliqueSeq n} {A : Finset (Fin n)} {s : Bool}

theorem g2_snoc_block (i : Fin C.m) : (g2_snoc C A s).block i.castSucc = C.block i :=
  Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) _ _ _
theorem g2_snoc_sign (i : Fin C.m) : (g2_snoc C A s).sign i.castSucc = C.sign i :=
  Fin.snoc_castSucc (α := fun _ => Bool) _ _ _
theorem g2_snoc_block_last : (g2_snoc C A s).block (Fin.last C.m) = A :=
  Fin.snoc_last (α := fun _ => Finset (Fin n)) _ _
theorem g2_snoc_sign_last : (g2_snoc C A s).sign (Fin.last C.m) = s :=
  Fin.snoc_last (α := fun _ => Bool) _ _

theorem g2_snoc_rem {i : ℕ} (hi : i ≤ C.m) : (g2_snoc C A s).rem i = C.rem i := by
  ext v
  rw [g2_memrem, g2_memrem]
  constructor
  · intro h j hj
    have := h j.castSucc hj
    rwa [g2_snoc_block] at this
  · intro h j hj
    have hj' : (j : ℕ) < C.m := hj.trans_le hi
    have e : j = (⟨j, hj'⟩ : Fin C.m).castSucc := rfl
    rw [e, g2_snoc_block]; exact h _ hj

theorem g2_snoc_fixed {i : ℕ} (hi : i ≤ C.m) : (g2_snoc C A s).fixedGraph i = C.fixedGraph i := by
  ext u v
  constructor
  · rintro ⟨hne, j, hj, h⟩
    have hj' : (j : ℕ) < C.m := hj.trans_le hi
    have e : j = (⟨j, hj'⟩ : Fin C.m).castSucc := rfl
    refine ⟨hne, ⟨j, hj'⟩, hj, ?_⟩
    rw [e, g2_snoc_block, g2_snoc_sign, ← e, g2_snoc_rem (Nat.succ_le_of_lt hj')] at h
    exact h
  · rintro ⟨hne, j, hj, h⟩
    refine ⟨hne, j.castSucc, hj, ?_⟩
    rw [g2_snoc_block, g2_snoc_sign]
    have : (g2_snoc C A s).rem ((j.castSucc : Fin (C.m + 1)) + 1) = C.rem (j + 1) :=
      g2_snoc_rem (Nat.succ_le_of_lt j.2)
    rw [this]; exact h

theorem g2_restriction_ext {B : Type} [BooleanAlgebra B] {ρ ρ' : Restriction B}
    (h1 : ρ.free = ρ'.free) (h2 : ρ.fixed = ρ'.fixed) : ρ = ρ' := by
  cases ρ; cases ρ'; simp only at h1 h2; subst h1; subst h2; rfl

theorem g2_snoc_restriction {i : ℕ} (hi : i ≤ C.m) :
    (g2_snoc C A s).restriction i = C.restriction i := by
  refine g2_restriction_ext ?_ (g2_snoc_fixed hi)
  change completeOn _ = completeOn _
  rw [g2_snoc_rem hi]

theorem g2_snoc_pre {f : SimpleGraph (Fin n) → Bool} (h : g2_Pre C f) (hA : A ⊆ C.rem C.m)
    (h1 : cutoff n ≤ A.card) (h2 : A.card ≤ (C.rem C.m).card / 2)
    (h3 : IsStrong f (C.restriction C.m) (C.rem C.m) s)
    (h4 : (C.restriction C.m).Accepts f s (twoCliques A (C.rem C.m \ A)))
    (h5 : ∀ A' ⊆ C.rem C.m, cutoff n ≤ A'.card → A'.card < A.card →
      ¬ (C.restriction C.m).Accepts f s (twoCliques A' (C.rem C.m \ A')))
    (h6 : 2 * (n - (C.rem C.m).card) < n) : g2_Pre (g2_snoc C A s) f := by
  have r1 : ∀ i : Fin C.m, (g2_snoc C A s).rem (i.castSucc : Fin (C.m + 1)) = C.rem i :=
    fun i => g2_snoc_rem i.2.le
  have r2 : ∀ i : Fin C.m, (g2_snoc C A s).restriction (i.castSucc : Fin (C.m + 1)) =
    C.restriction i := fun i => g2_snoc_restriction i.2.le
  have l1 : (g2_snoc C A s).rem (Fin.last C.m) = C.rem C.m := g2_snoc_rem le_rfl
  have l2 : (g2_snoc C A s).restriction (Fin.last C.m) = C.restriction C.m :=
    g2_snoc_restriction le_rfl
  constructor <;> refine fun i => Fin.lastCases ?_ (fun i => ?_) i
  · rw [g2_snoc_block_last, l1]; exact hA
  · rw [g2_snoc_block, r1]; exact h.block_subset i
  · rw [g2_snoc_block_last]; exact h1
  · rw [g2_snoc_block]; exact h.le_card i
  · rw [g2_snoc_block_last, l1]; exact h2
  · rw [g2_snoc_block, r1]; exact h.card_le i
  · rw [g2_snoc_sign_last, l1, l2]; exact h3
  · rw [g2_snoc_sign, r1, r2]; exact h.strong i
  · rw [g2_snoc_sign_last, g2_snoc_block_last, l1, l2]; exact h4
  · rw [g2_snoc_sign, g2_snoc_block, r1, r2]; exact h.accepts i
  · rw [g2_snoc_sign_last, g2_snoc_block_last, l1, l2]; exact h5
  · rw [g2_snoc_sign, g2_snoc_block, r1, r2]; exact h.least i
  · rw [l1]; exact h6
  · rw [r1]; exact h.continues i

theorem g2_rem_card_add {f : SimpleGraph (Fin n) → Bool} (h : g2_Pre C f) (hd : 1 ≤ cutoff n) {i : ℕ} (hi : i ≤ C.m) :
    (C.rem i).card + i ≤ n := by
  induction i with
  | zero => simpa using g2_rem_card_le (C := C) 0
  | succ k ih =>
    have ih := ih (by omega)
    let j : Fin C.m := ⟨k, hi⟩
    have h1 := g2_rem_succ h.block_subset j
    have h4 := Finset.card_sdiff_of_subset (h.block_subset j)
    rw [← h1] at h4
    have h5 := Finset.card_le_card (h.block_subset j)
    have h6 := h.le_card j
    simp only [j] at h1 h4 h5 h6
    omega

theorem g2_exists_chain {f : SimpleGraph (Fin n) → Bool} (hf : IsGraphProperty f) (hm : Monotone f)
    (hn : IsNontrivial f) (h8 : g2_H8 f)
    (h9 : ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
      (1 / 4 : ℝ) * n ≤ S.card → ρ.Nonconstant f → ∃ s, IsStrong f ρ S s)
    (hd : 4 * cutoff n ≤ n) (hd1 : 1 ≤ cutoff n) : ∃ C : CliqueSeq n, C.IsChain f := by
  classical
  by_contra hno
  have key : ∀ k : ℕ, ∃ C : CliqueSeq n, g2_Pre C f ∧ C.m = k := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨0, fun i => i.elim0, fun i => i.elim0⟩, ?_, rfl⟩
      constructor <;> exact fun i => i.elim0
    | succ k ih =>
      obtain ⟨C, h, hk⟩ := ih
      have hcont : 2 * (n - (C.rem C.m).card) < n := by
        by_contra hc
        exact hno ⟨C, h.block_subset, h.le_card, h.card_le, h.strong, h.accepts, h.least,
          h.continues, not_lt.1 hc⟩
      have hS := g2_rem_card_le (C := C) C.m
      have hnc := g2_nonconst h hf hm hn h8 hd le_rfl
      have hle := g2_rem_ge h le_rfl
      obtain ⟨s, hst⟩ := h9 _ _ (g2_ordinary h.block_subset hf C.m) (by
        have : (n : ℝ) ≤ 4 * (C.rem C.m).card := by exact_mod_cast hle
        linarith) hnc
      let Q : ℕ → Prop := fun a => cutoff n ≤ a ∧ ∃ A ⊆ C.rem C.m, A.card = a ∧
        (C.restriction C.m).Accepts f s (twoCliques A (C.rem C.m \ A))
      have hQ : Q ((C.rem C.m).card / 2) := by
        obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq (s := C.rem C.m)
          (n := (C.rem C.m).card / 2) (Nat.div_le_self _ _)
        exact ⟨by omega, A, hA, hc, (hst A hA hc).1⟩
      have hex : ∃ a, Q a := ⟨_, hQ⟩
      obtain ⟨h1, A, hA, hAc, hacc⟩ := Nat.find_spec hex
      refine ⟨g2_snoc C A s, g2_snoc_pre h hA (hAc ▸ h1) (hAc ▸ Nat.find_min' hex hQ) hst hacc ?_ hcont,
        by change C.m + 1 = _; rw [hk]⟩
      intro A' hA' h2 h3 h4
      rw [hAc] at h3
      exact Nat.find_min hex h3 ⟨h2, A', hA', rfl, h4⟩
  obtain ⟨C, h, hk⟩ := key (n + 1)
  have := g2_rem_card_add h hd1 (le_refl C.m)
  omega

/-- Elementary size facts for large `n`. -/
theorem g2_large {n : ℕ} (K : ℕ) (hn : (2 * K) * (2 * K) ≤ n) (hK : 1 ≤ K) :
    K * cutoff n ≤ n ∧ 1 ≤ cutoff n := by
  have h1 := g2_sqrt_ge hn
  have h2 := g2_cutoff_le n
  have h3 := g2_sq n
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  push_cast at h1
  constructor
  · have : (K : ℝ) * cutoff n ≤ n := by nlinarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ cutoff n := by linarith [g2_sqrt_le_cutoff n]
    exact_mod_cast this

theorem g2_lowCost_mono {δ δ' : ℝ} (h : δ ≤ δ') {f : SimpleGraph (Fin n) → Bool}
    (hf : IsLowCost δ f) : IsLowCost δ' f :=
  ⟨hf.property, hf.monotone, hf.nontrivial, hf.cost.trans (by gcongr)⟩

end
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

section Large
variable {n : ℕ} {C : CliqueSeq n} {f : SimpleGraph (Fin n) → Bool}

/-- On the detaching sign of a block, the completion splits off that block. -/
theorem g2_comp_split (hs : ∀ i : Fin C.m, C.block i ⊆ C.rem i) (i : Fin C.m) :
    g2_comp C C.m (C.sign i) ⊓ completeOn (C.rem i) ≤
      twoCliques (C.block i) (C.rem i \ C.block i) := by
  rintro u v ⟨h, hne, hu, hv⟩
  have e := g2_comp_eval hs C.m (C.sign i)
  by_cases a : u ∈ C.block i <;> by_cases b : v ∈ C.block i
  · exact Or.inl ⟨hne, a, b⟩
  · exact absurd rfl ((e.cross i i.2 u a v (by
      rw [g2_rem_succ hs]; exact Finset.mem_sdiff.2 ⟨hv, b⟩)).1 h)
  · exact absurd rfl ((e.cross i i.2 v b u (by
      rw [g2_rem_succ hs]; exact Finset.mem_sdiff.2 ⟨hu, a⟩)).1 h.symm)
  · exact Or.inr ⟨hne, Finset.mem_sdiff.2 ⟨hu, a⟩, Finset.mem_sdiff.2 ⟨hv, b⟩⟩

open Classical in
theorem g2_large_deg (h : g2_Pre C f) (hf : IsGraphProperty f) (hm : Monotone f)
    (hT : 24 * graphR f < n * cutoff n) {i : Fin C.m} (hi : cutoff n < (C.block i).card)
    {M : SimpleGraph (Fin n)} (hM : C.IsFixedMinterm f (C.sign i) M) {x : Fin n}
    (hx : x ∈ C.block i) : cutoff n ≤ 2 * (Finset.univ.filter fun u => M.Adj x u).card := by
  have hs := h.block_subset
  have hP := g2_trace hm hM (C.restriction i) (g2_comp_anti hs i.2.le _)
  have hPA : M ⊓ (C.restriction i).free ≤ twoCliques (C.block i) (C.rem i \ C.block i) :=
    (inf_le_inf_right _ hM.2).trans (g2_comp_split hs i)
  have hc : ((C.block i).erase x).card + 1 = (C.block i).card := Finset.card_erase_add_one hx
  have key := g2_embed hm (g2_ordinary hs hf i) (hs i) hP hPA hx
    (h.least i _ ((Finset.erase_subset _ _).trans (hs i)) (by omega) (by omega))
  set k := {z | z ∈ C.block i ∧ (M ⊓ (C.restriction i).free).Adj x z}.ncard with hk
  have hkle : k ≤ (Finset.univ.filter fun u => M.Adj x u).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro z hz
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz.2.1⟩)
  by_contra hcon
  push Not at hcon
  have h1 := h.continues i
  have h2 := h.card_le i
  have h3 := g2_rem_card_le (C := C) i
  have h4 : n ≤ 4 * ((C.rem i).card - (C.block i).card + 1) := by omega
  have h5 : cutoff n ≤ 2 * ((C.block i).card - k) := by omega
  have h6 := Nat.mul_le_mul h4 h5
  rw [show 4 * ((C.rem i).card - (C.block i).card + 1) * (2 * ((C.block i).card - k)) =
    8 * (((C.rem i).card - (C.block i).card + 1) * ((C.block i).card - k)) by ring] at h6
  have h7 := h6.trans (Nat.mul_le_mul_left 8 key)
  omega

theorem g2_block_disj (hs : ∀ i : Fin C.m, C.block i ⊆ C.rem i) (I : Set (Fin C.m)) :
    I.PairwiseDisjoint C.block := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  exact fun v hi hj => hij (g2_uniq hs hi hj)

theorem g2_large_sum (h : g2_Pre C f) (hf : IsGraphProperty f) (hm : Monotone f)
    (hT : 24 * graphR f < n * cutoff n) {M : Bool → SimpleGraph (Fin n)}
    (hM : ∀ s, C.IsFixedMinterm f s (M s)) :
    (∑ i with cutoff n < (C.block i).card, (C.block i).card) * cutoff n ≤ 24 * graphR f := by
  classical
  let D : Fin n → ℕ := fun x => 2 * (Finset.univ.filter fun u => (M true).Adj x u).card +
    2 * (Finset.univ.filter fun u => (M false).Adj x u).card
  calc _ = ∑ i with cutoff n < (C.block i).card, ∑ _x ∈ C.block i, cutoff n := by
        rw [Finset.sum_mul]; simp
    _ ≤ ∑ i with cutoff n < (C.block i).card, ∑ x ∈ C.block i, D x := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun x hx => ?_
        have := g2_large_deg h hf hm hT (Finset.mem_filter.1 hi).2 (hM (C.sign i)) hx
        refine this.trans ?_
        cases C.sign i <;> simp only [D] <;> omega
    _ = ∑ x ∈ (Finset.univ.filter fun i => cutoff n < (C.block i).card).biUnion C.block, D x :=
        (Finset.sum_biUnion (g2_block_disj h.block_subset _)).symm
    _ ≤ ∑ x, D x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by
        simp only [D, Finset.sum_add_distrib, ← Finset.mul_sum, g2_degree_sum]
        have a := g2_min_card (hM true).1
        have b := g2_min_card (hM false).1
        omega

end Large

section Run
variable {n : ℕ} {C : CliqueSeq n} {f : SimpleGraph (Fin n) → Bool}

theorem g2_next (i : Fin C.m) (h : C.BeforeFinalRun i) : ∃ j : Fin C.m, i < j ∧
    C.sign j = !C.sign i ∧ ∀ k, i < k → k < j → C.sign k = C.sign i := by
  obtain ⟨j, ⟨h1, h2⟩, h3⟩ := g2_first (P := fun j => i < j ∧ C.sign j ≠ C.sign i) h
  refine ⟨j, h1, ?_, fun k hk hkj => ?_⟩
  · revert h2; cases C.sign j <;> cases C.sign i <;> simp
  · by_contra hc; exact h3 k hkj ⟨hk, hc⟩

/-- Lemma 12, from the instantiated forms of Lemmas 9 and 10. -/
theorem g2_lemma12 (h : g2_Pre C f) (hf : IsGraphProperty f) (hm : Monotone f)
    (hnc : ∀ i ≤ C.m, (C.restriction i).Nonconstant f) (ε : ℝ)
    (h9 : ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
      (1 / 4 : ℝ) * n ≤ S.card → ρ.Nonconstant f → ∃ s, IsStrong f ρ S s)
    (h10 : ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
      (1 / 4 : ℝ) * n ≤ S.card → ρ.Nonconstant f → ∀ s : Bool, IsStrong f ρ S s →
        (∀ P, ρ.Accepts f (!s) P → P.edgeSet.ncard ≤ 3 * graphR f →
          ∀ X ⊆ S, X.card = cutoff n → (closedNbhd P X).ncard ≤ S.card / 2 →
            ({v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)}.ncard : ℝ) ≤ ε * n) ∧
        ∀ A ⊆ S, cutoff n ≤ A.card → A.card ≤ S.card / 2 →
          ¬ ρ.Accepts f (!s) (twoCliques A (S \ A)))
    (hsize : ∀ k, 32 * (C.block k).card ≤ n) (hn : 64 ≤ n)
    (i : Fin C.m) (hi : C.BeforeFinalRun i) (M : SimpleGraph (Fin n))
    (hM : C.IsFixedMinterm f (!C.sign i) M) :
    ((C.terminal).card : ℝ) ≤ ε * n +
      {e | e ∈ M.edgeSet ∧ ∃ u ∈ C.block i, ∃ w ∈ C.terminal, e = s(u, w)}.ncard := by
  classical
  have hs := h.block_subset
  obtain ⟨j, hij, hsj, hrun⟩ := g2_next i hi
  set σ := C.sign i with hσ
  set S := C.block i ∪ C.rem j with hS
  have hremS : C.rem j ⊆ S := Finset.subset_union_right
  have hfreele : (C.restriction j).free ≤ completeOn S := g2_completeOn_mono hremS
  set ρ := release (C.restriction j) (completeOn S) with hρ
  have hbg : ∀ s, ρ.background s = (C.restriction j).background s \ completeOn S :=
    fun s => release_bg hfreele s
  have hsup : ∀ s, g2_comp C j s ≤ ρ.background s ⊔ ρ.free := by
    intro s
    rw [hbg]
    change _ ≤ _ \ completeOn S ⊔ completeOn S
    rw [sdiff_sup_self]
    exact sup_le_sup_left hfreele _
  have ev := g2_eval hs j σ
  have hord : IsOrdinary f ρ S := by
    refine g2_ordinary_of_const hf rfl σ ?_
    intro u hu v hv v' hv' hadj
    rw [hbg] at hadj ⊢
    rw [hS, Finset.notMem_union] at hu
    rcases g2_cases hs j u with hu' | ⟨k, hk, hu'⟩
    · exact absurd hu' hu.2
    · have hki : k ≠ i := fun h => hu.1 (h ▸ hu')
      have key : ∀ v ∈ S, ((C.restriction j).background σ).Adj u v ↔ C.sign k ≠ σ := by
        intro v hv
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · refine ev.cross k hk u hu' v ?_
          rcases Finset.mem_union.1 hv with h | h
          · exact g2_later hs hlt h
          · exact g2_rem_anti hk h
        · rcases Finset.mem_union.1 hv with h | h
          · rw [SimpleGraph.adj_comm, ev.cross i hij v h u (g2_later hs hgt hu')]
            rw [hrun k hgt hk]
          · exact ev.cross k hk u hu' v (g2_rem_anti hk h)
      rw [SimpleGraph.sdiff_adj] at hadj ⊢
      refine ⟨(key v' hv').2 ((key v hv).1 hadj.1), fun h => ?_⟩
      have := Finset.mem_union.1 h.2.1
      tauto
  have hn4 : n ≤ 4 * (C.rem j).card := g2_rem_ge h j.2.le
  have hScard : (C.rem j).card ≤ S.card := Finset.card_le_card hremS
  have hlin : (1 / 4 : ℝ) * n ≤ S.card := by
    have : (n : ℝ) ≤ 4 * S.card := by exact_mod_cast hn4.trans (Nat.mul_le_mul_left 4 hScard)
    linarith
  have hncj := hnc j j.2.le
  rw [g2_nonconst_iff hm _ σ] at hncj
  have hnc' : ρ.Nonconstant f := by
    rw [nonconstant_iff hm σ]
    constructor
    · exact ⟨le_rfl, le_antisymm (Bool.le_true _) (hncj.1 ▸ signed_mono hm σ (hsup σ))⟩
    · rintro ⟨-, h1⟩
      rw [sup_bot_eq, hbg] at h1
      have := signed_mono hm σ (sdiff_le (a := (C.restriction j).background σ) (b := completeOn S))
      rw [h1, hncj.2] at this
      exact absurd this (by decide)
  have hSi : S \ C.block i = C.rem j := by
    ext v
    simp only [hS, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · tauto
    · exact fun h => ⟨Or.inr h, fun h' => g2_notMem_rem hij h' h⟩
  have hacc : ρ.Accepts f σ (twoCliques (C.block i) (S \ C.block i)) := by
    refine ⟨?_, le_antisymm (Bool.le_true _) (hncj.1 ▸ signed_mono hm σ ?_)⟩
    · exact sup_le (g2_completeOn_mono Finset.subset_union_left)
        (g2_completeOn_mono Finset.sdiff_subset)
    · rw [hSi, hbg]
      rintro u v (huv | huv)
      · by_cases hin : (completeOn S).Adj u v
        · right
          obtain ⟨hne, hu, hv⟩ := hin
          rcases Finset.mem_union.1 hu with a | a <;> rcases Finset.mem_union.1 hv with b | b
          · exact Or.inl ⟨hne, a, b⟩
          · exact absurd rfl ((ev.cross i hij u a v (g2_rem_anti hij b)).1 huv)
          · exact absurd rfl ((ev.cross i hij v b u (g2_rem_anti hij a)).1 huv.symm)
          · exact Or.inr ⟨hne, a, b⟩
        · exact Or.inl ⟨huv, hin⟩
      · exact Or.inr (Or.inr huv)
  have hci := hsize i
  have hcj := hsize j
  obtain ⟨s, hst⟩ := h9 ρ S hord hlin hnc'
  obtain ⟨c1, c2⟩ := h10 ρ S hord hlin hnc' s hst
  have hsσ : s = σ := by
    by_contra hne
    have : (!s) = σ := by revert hne; cases s <;> cases σ <;> simp
    exact c2 _ Finset.subset_union_left (h.le_card i) (by omega) (this ▸ hacc)
  subst hsσ
  obtain ⟨X, hXj, hXc⟩ := Finset.exists_subset_card_eq (h.le_card j)
  have hP := g2_trace hm hM ρ ((g2_comp_anti hs j.2.le _).trans (hsup _))
  set P := M ⊓ ρ.free with hPdef
  have evm := g2_comp_eval hs C.m (!σ)
  have hPout : ∀ u ∈ C.block j, ∀ v, P.Adj u v → v ∈ C.block i ∪ C.block j := by
    intro u hu v huv
    have hv : v ∈ S := huv.2.2.2
    rw [Finset.mem_union]
    rcases Finset.mem_union.1 hv with a | a
    · exact Or.inl a
    · by_contra hc
      push Not at hc
      have : v ∈ C.rem (j + 1) := by
        rw [g2_rem_succ hs]; exact Finset.mem_sdiff.2 ⟨a, hc.2⟩
      exact (evm.cross j j.2 u hu v this).1 (hM.2 huv.1) hsj
  have hN : closedNbhd P X ⊆ ((C.block i ∪ C.block j : Finset (Fin n)) : Set (Fin n)) := by
    rintro v (hv | ⟨x, hx, hxv⟩)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (hXj hv))
    · exact hPout x (hXj hx) v hxv
  have hNc : (closedNbhd P X).ncard ≤ S.card / 2 := by
    have h1 := Set.ncard_le_ncard hN (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := Finset.card_union_le (C.block i) (C.block j)
    omega
  have hPc : P.edgeSet.ncard ≤ 3 * graphR f :=
    (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inf_le_left) (Set.toFinite _)).trans
      (g2_min_card hM.1)
  have hbad := c1 P hP hPc X (hXj.trans ((hs j).trans hremS)) hXc hNc
  set Bad := {v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)} with hBad
  set E := {e | e ∈ M.edgeSet ∧ ∃ u ∈ C.block i, ∃ w ∈ C.terminal, e = s(u, w)} with hE
  have hW : ∀ w ∈ C.terminal, w ∈ C.rem (j + 1) := fun w hw => g2_rem_anti j.2 hw
  have hWn : ∀ w ∈ C.terminal, ∀ k : Fin C.m, w ∉ C.block k := fun w hw k hk =>
    g2_notMem_rem k.2 hk hw
  have good : ∀ w, ∃ z, w ∈ (C.terminal : Set (Fin n)) \ Bad → z ∈ C.block i ∧ M.Adj z w := by
    intro w
    by_cases hw : w ∈ (C.terminal : Set (Fin n)) \ Bad
    swap
    · exact ⟨w, fun h => absurd h hw⟩
    obtain ⟨hw, hwb⟩ := hw
    have hwS : w ∈ S := hremS (g2_rem_anti (Nat.le_succ _) (hW w hw))
    have hw2 : w ∈ closedNbhd P (closedNbhd P X) := by
      by_contra hc; exact hwb ⟨hwS, hc⟩
    have hnot : w ∉ C.block i ∪ C.block j := by
      rw [Finset.notMem_union]; exact ⟨hWn w hw i, hWn w hw j⟩
    rcases hw2 with hw2 | ⟨z, hz, hzw⟩
    · exact absurd (hN hw2) hnot
    · refine ⟨z, fun _ => ⟨?_, hzw.1⟩⟩
      rcases Finset.mem_union.1 (Finset.mem_coe.1 (hN hz)) with a | a
      · exact a
      · exact absurd (hPout z a w hzw) hnot
  choose z hz using good
  have h1 : ((C.terminal : Set (Fin n)) \ Bad).ncard ≤ E.ncard := by
    have hinj : Set.InjOn (fun w => s(z w, w)) ((C.terminal : Set (Fin n)) \ Bad) := by
      intro w hw w' hw' he
      rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd (h1 ▸ (hz w hw).1) (hWn w' hw'.1 i)
    rw [← hinj.ncard_image]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hz w hw).2, z w, (hz w hw).1, w, hw.1, rfl⟩
  have h2 : C.terminal.card ≤ Bad.ncard + ((C.terminal : Set (Fin n)) \ Bad).ncard := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    intro w hw
    by_cases h : w ∈ Bad
    · exact Or.inl h
    · exact Or.inr ⟨hw, h⟩
  have h3 : (C.terminal.card : ℝ) ≤ Bad.ncard + E.ncard := by exact_mod_cast h2.trans (by omega)
  linarith

end Run
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

section
variable {n : ℕ} {C : CliqueSeq n} {f : SimpleGraph (Fin n) → Bool}

open Classical in
/-- The vertices in blocks of size `d` in the final run. -/
noncomputable def g2_Sf (C : CliqueSeq n) : Finset (Fin n) :=
  (Finset.univ.filter fun i => ¬ C.BeforeFinalRun i ∧ (C.block i).card = cutoff n).biUnion C.block

theorem g2_mem_Sf {v : Fin n} : v ∈ g2_Sf C ↔
    ∃ i, ¬ C.BeforeFinalRun i ∧ (C.block i).card = cutoff n ∧ v ∈ C.block i := by
  classical
  simp [g2_Sf, and_assoc]

theorem g2_final (h : g2_Pre C f) (hf : IsGraphProperty f) (hm : Monotone f) (h8 : g2_H8 f)
    (hnc : ∀ i ≤ C.m, (C.restriction i).Nonconstant f) (hd1 : 1 ≤ cutoff n)
    (hd : cutoff n ≤ (g2_Sf C).card) (hlin : n ≤ 4 * (g2_Sf C).card) : False := by
  classical
  have hs := h.block_subset
  obtain ⟨v₀, hv₀⟩ : (g2_Sf C).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i₀, hi₀, hmin⟩ := g2_first (P := fun i => ¬ C.BeforeFinalRun i)
    ((g2_mem_Sf.1 hv₀).imp fun i hi => hi.1)
  set σ := C.sign i₀ with hσ
  have hlate : ∀ k, i₀ ≤ k → C.sign k = σ := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk
    · rfl
    · by_contra hc; exact hi₀ ⟨k, hk, hc⟩
  have hSf : ∀ v ∈ g2_Sf C, ∃ k, i₀ ≤ k ∧ C.sign k = σ ∧ (C.block k).card = cutoff n ∧
      C.block k ⊆ g2_Sf C ∧ v ∈ C.block k := by
    intro v hv
    obtain ⟨k, h1, h2, h3⟩ := g2_mem_Sf.1 hv
    have hk : i₀ ≤ k := not_lt.1 fun hlt => hmin k hlt h1
    exact ⟨k, hk, hlate k hk, h2, fun w hw => g2_mem_Sf.2 ⟨k, h1, h2, hw⟩, h3⟩
  set G := g2_comp C C.m σ with hG
  have ev := g2_comp_eval hs C.m σ
  have key : ∀ v ∈ g2_Sf C, ∀ u, u ∉ g2_Sf C →
      (G.Adj u v ↔ ∃ k, k < i₀ ∧ u ∈ C.block k ∧ C.sign k ≠ σ) := by
    intro v hv u hu
    obtain ⟨k, hk, hsk, -, hsub, hvk⟩ := hSf v hv
    constructor
    · intro hadj
      rcases g2_cases hs C.m u with hu' | ⟨l, -, hul⟩
      · exact absurd hsk ((ev.cross k k.2 v hvk u (g2_rem_anti k.2 hu')).1 hadj.symm)
      · rcases lt_or_ge l i₀ with hl | hl
        · exact ⟨l, hl, hul, (ev.cross l l.2 u hul v (g2_later hs (hl.trans_le hk) hvk)).1 hadj⟩
        · rcases lt_trichotomy l k with h1 | h1 | h1
          · exact absurd (hlate l hl) ((ev.cross l l.2 u hul v (g2_later hs h1 hvk)).1 hadj)
          · exact absurd (hsub (h1 ▸ hul)) hu
          · exact absurd hsk ((ev.cross k k.2 v hvk u (g2_later hs h1 hul)).1 hadj.symm)
    · rintro ⟨l, hl, hul, hsl⟩
      exact (ev.cross l l.2 u hul v (g2_later hs (hl.trans_le hk) hvk)).2 hsl
  set ρ := release ((C.restriction C.m).narrow ⊥ σ) (completeOn (g2_Sf C)) with hρ
  have hbg : ρ.background σ = G \ completeOn (g2_Sf C) := by
    rw [hρ, release_bg (by rw [narrow_free, inf_bot_eq]; exact bot_le), narrow_bg_fill, sdiff_bot]
    rfl
  have hord : IsOrdinary f ρ (g2_Sf C) := by
    refine g2_ordinary_of_const hf rfl σ ?_
    intro u hu v hv v' hv' hadj
    rw [hbg, SimpleGraph.sdiff_adj] at hadj ⊢
    exact ⟨(key v' hv' u hu).2 ((key v hv u hu).1 hadj.1), fun h => hu h.2.1⟩
  have hGt : signed f σ G = true := ((g2_nonconst_iff hm C.m σ).1 (hnc _ le_rfl)).1
  have hlin' : (1 / 4 : ℝ) * n ≤ (g2_Sf C).card := by
    have : (n : ℝ) ≤ 4 * (g2_Sf C).card := by exact_mod_cast hlin
    linarith
  -- the empty graph rejects
  have hrem : g2_Sf C ⊆ C.rem i₀ := fun v hv => by
    obtain ⟨k, hk, -, -, -, hvk⟩ := hSf v hv
    exact g2_rem_anti hk (hs k hvk)
  have hrej : ¬ ρ.Accepts f σ ⊥ := by
    rintro ⟨-, h1⟩
    rw [sup_bot_eq, hbg] at h1
    have hr4 := g2_rem_ge h i₀.2.le
    have h2 := (h8 _ _ (g2_ordinary hs hf i₀) (by
      have : (n : ℝ) ≤ 4 * (C.rem i₀).card := by exact_mod_cast hr4
      linarith) (hnc _ i₀.2.le) σ).1 ((G \ completeOn (g2_Sf C)) ⊓ completeOn (C.rem i₀)) ?_
    · have h3 : (g2_Sf C).card ≤ {v | v ∈ C.rem i₀ ∧ ∀ u,
          ¬ ((G \ completeOn (g2_Sf C)) ⊓ completeOn (C.rem i₀)).Adj v u}.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        intro v hv
        refine ⟨hrem hv, fun u hu => ?_⟩
        obtain ⟨⟨h4, h5⟩, -, -, h6⟩ := hu
        have hu' : u ∉ g2_Sf C := fun hc => h5 ⟨h4.ne, hv, hc⟩
        obtain ⟨k, hk, huk, -⟩ := (key v hv u hu').1 h4.symm
        exact g2_notMem_rem hk huk h6
      omega
    · refine ⟨inf_le_right, le_antisymm (Bool.le_true _) (h1 ▸ signed_mono hm σ ?_)⟩
      intro u v huv
      rcases g2_comp_anti hs i₀.2.le σ huv.1 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨huv, h4⟩
  have hle : G ≤ ρ.background σ ⊔ ρ.free := by
    rw [hbg]; change G ≤ G \ _ ⊔ completeOn (g2_Sf C)
    rw [sdiff_sup_self]; exact le_sup_left
  have hnc' : ρ.Nonconstant f := by
    rw [nonconstant_iff hm σ]
    exact ⟨⟨le_rfl, le_antisymm (Bool.le_true _) (hGt ▸ signed_mono hm σ hle)⟩, hrej⟩
  refine (h8 ρ _ hord hlin' hnc' σ).2 (G ⊓ ρ.free) inf_le_right ?_ ⟨inf_le_right,
    le_antisymm (Bool.le_true _) (hGt ▸ signed_mono hm σ ?_)⟩
  · intro v
    by_cases hv : v ∈ g2_Sf C
    · obtain ⟨k, hk, hsk, hck, hsub, hvk⟩ := hSf v hv
      rw [← hck, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro u ⟨h4, -, -, hu⟩
      obtain ⟨l, hl, hsl, -, -, hul⟩ := hSf u hu
      rcases lt_trichotomy l k with h1 | h1 | h1
      · exact absurd hsl ((ev.cross l l.2 u hul v (g2_later hs h1 hvk)).1 h4.symm)
      · exact h1 ▸ hul
      · exact absurd hsk ((ev.cross k k.2 v hvk u (g2_later hs h1 hul)).1 h4)
    · have : (G ⊓ ρ.free).neighborSet v = ∅ := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, -, h5, -⟩; exact hv h5
      rw [this]; simp
  · intro u v huv
    rcases hle huv with h4 | h4
    · exact Or.inl h4
    · exact Or.inr ⟨huv, h4⟩

open Classical in
/-- The edges counted in Lemma 12 for different blocks are disjoint. -/
theorem g2_before_sum (h : g2_Pre C f) {M : Bool → SimpleGraph (Fin n)}
    (hM : ∀ s, C.IsFixedMinterm f s (M s)) (I : Finset (Fin C.m)) :
    ∑ i ∈ I, {e | e ∈ (M (!C.sign i)).edgeSet ∧ ∃ u ∈ C.block i, ∃ w ∈ C.terminal,
      e = s(u, w)}.ncard ≤ 6 * graphR f := by
  let E : Fin C.m → Finset (Sym2 (Fin n)) := fun i => (Set.toFinite
    {e | e ∈ (M (!C.sign i)).edgeSet ∧ ∃ u ∈ C.block i, ∃ w ∈ C.terminal, e = s(u, w)}).toFinset
  have hE : ∀ i e, e ∈ E i ↔ e ∈ (M (!C.sign i)).edgeSet ∧
      ∃ u ∈ C.block i, ∃ w ∈ C.terminal, e = s(u, w) := by intro i e; simp [E]
  have h1 : ∑ i ∈ I, {e | e ∈ (M (!C.sign i)).edgeSet ∧ ∃ u ∈ C.block i, ∃ w ∈ C.terminal,
      e = s(u, w)}.ncard = ∑ i ∈ I, (E i).card :=
    Finset.sum_congr rfl fun i _ => Set.ncard_eq_toFinset_card _ _
  rw [h1, ← Finset.card_biUnion]
  · have a := g2_min_card (hM true).1
    have b := g2_min_card (hM false).1
    have c : (I.biUnion E).card ≤ ((M true).edgeSet ∪ (M false).edgeSet).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro e he
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 he)
      have := ((hE i e).1 hi).1
      revert this
      cases C.sign i
      · exact fun h => Or.inl h
      · exact fun h => Or.inr h
    have d := Set.ncard_union_le (M true).edgeSet (M false).edgeSet
    omega
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hi hj
    obtain ⟨-, u, hu, w, hw, rfl⟩ := (hE i e).1 hi
    obtain ⟨-, u', hu', w', hw', he⟩ := (hE j _).1 hj
    rcases Sym2.eq_iff.1 he with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hij (g2_uniq h.block_subset hu (h2 ▸ hu'))
    · exact g2_notMem_rem i.2 hu (h2 ▸ hw')

open Classical in
theorem g2_cover (h : g2_Pre C f) : n ≤ C.terminal.card +
    (∑ i with cutoff n < (C.block i).card, (C.block i).card) +
    (Finset.univ.filter fun i => C.BeforeFinalRun i).card * cutoff n + (g2_Sf C).card := by
  let L := (Finset.univ.filter fun i => cutoff n < (C.block i).card).biUnion C.block
  let B := (Finset.univ.filter fun i => C.BeforeFinalRun i ∧ (C.block i).card = cutoff n).biUnion C.block
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ ((C.terminal ∪ L) ∪ B) ∪ g2_Sf C := by
    intro v _
    simp only [Finset.mem_union]
    rcases g2_cases h.block_subset C.m v with hv | ⟨j, -, hv⟩
    · exact Or.inl (Or.inl (Or.inl hv))
    · rcases eq_or_lt_of_le (h.le_card j) with h2 | h2
      · by_cases h3 : C.BeforeFinalRun j
        · left; right
          exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h2.symm⟩, hv⟩
        · exact Or.inr (g2_mem_Sf.2 ⟨j, h3, h2.symm, hv⟩)
      · left; left; right
        exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, hv⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have a1 := Finset.card_union_le ((C.terminal ∪ L) ∪ B) (g2_Sf C)
  have a2 := Finset.card_union_le (C.terminal ∪ L) B
  have a3 := Finset.card_union_le C.terminal L
  have a4 : L.card ≤ ∑ i with cutoff n < (C.block i).card, (C.block i).card := Finset.card_biUnion_le
  have a5 : B.card ≤ (Finset.univ.filter fun i => C.BeforeFinalRun i).card * cutoff n := by
    refine (Finset.card_biUnion_le_card_mul _ _ (cutoff n) ?_).trans ?_
    · intro i hi; exact (Finset.mem_filter.1 hi).2.2.le
    · refine Nat.mul_le_mul_right _ (Finset.card_le_card ?_)
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩
  omega

end

/-- From the increasing large-`n` case to the full statement. -/
theorem g2_assemble (δ : ℝ) (hδ : 0 < δ) (n₀ : ℕ)
    (key : ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, ¬ IsLowCost δ f) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : SimpleGraph (Fin n) → Bool),
      IsGraphProperty f → (Monotone f ∨ Antitone f) → IsNontrivial f →
        c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ graphR f := by
  have hpos : (0 : ℝ) < ((n₀ : ℝ) + 1) ^ (3 / 2 : ℝ) := by positivity
  refine ⟨min δ (1 / ((n₀ : ℝ) + 1) ^ (3 / 2 : ℝ)), lt_min hδ (by positivity), ?_⟩
  have mono : ∀ (n : ℕ) (f : SimpleGraph (Fin n) → Bool),
      IsGraphProperty f → Monotone f → IsNontrivial f →
      min δ (1 / ((n₀ : ℝ) + 1) ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ graphR f := by
    intro n f hf hm hn
    rcases le_or_gt n₀ n with h | h
    · have h1 := key n h f
      by_contra hc
      push Not at hc
      refine h1 ⟨hf, hm, hn, hc.le.trans ?_⟩
      gcongr; exact min_le_left _ _
    · have h1 : 1 ≤ graphR f := by
        refine one_le_R _ ?_
        obtain ⟨⟨X, hX⟩, Y, hY⟩ := hn
        have e : ∀ G : SimpleGraph (Fin n), graphFn f {e | e.1 ∈ G.edgeSet} = f G := by
          intro G
          unfold graphFn
          congr 1
          ext u v
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
          constructor
          · rintro ⟨⟨e, he, h1, rfl⟩, -⟩; exact h1
          · intro h; exact ⟨⟨s(u, v), by simpa using h.ne, h, rfl⟩, h.ne⟩
        exact ⟨⟨_, (e X).trans hX⟩, _, (e Y).trans hY⟩
      have h2 : (1 : ℝ) ≤ graphR f := by exact_mod_cast h1
      refine le_trans ?_ h2
      calc _ ≤ 1 / ((n₀ : ℝ) + 1) ^ (3 / 2 : ℝ) * ((n₀ : ℝ) + 1) ^ (3 / 2 : ℝ) := by
            have : (n : ℝ) ≤ n₀ + 1 := by exact_mod_cast (by omega : n ≤ n₀ + 1)
            gcongr
            exact min_le_right _ _
        _ = 1 := by field_simp
  intro n f hf hm hn
  rcases hm with hm | hm
  · exact mono n f hf hm hn
  · have h1 := mono n (fun G => !f G) (fun G H h => by simp only [hf G H h])
      (fun G H h => by
        have := hm h
        revert this; change f H ≤ f G → (!f G) ≤ (!f H)
        cases f G <;> cases f H <;> simp) ⟨hn.2.imp fun X h => by simp [h], hn.1.imp fun X h => by simp [h]⟩
    refine h1.trans ?_
    exact_mod_cast R_compl_out (graphFn f)

end RandAKR.Aux

open RandAKR

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : SimpleGraph (Fin n) → Bool),
      IsGraphProperty f → (Monotone f ∨ Antitone f) → IsNontrivial f →
        c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ graphR f := by
  classical
  obtain ⟨δ₅, p5, n₅, h5⟩ := section_5_chain
  obtain ⟨δ₈, p8, n₈, h8⟩ := lemma_8 (1 / 4) (by norm_num)
  obtain ⟨δ₁₁, p11, n₁₁, h11⟩ := lemma_11 (1 / 16) (by norm_num)
  obtain ⟨c, hc, δ₁₂, p12, n₁₂, h12⟩ := lemma_12
  refine Aux.g2_assemble (min (min (min δ₅ δ₈) (min δ₁₁ δ₁₂)) (c / 192)) (by positivity)
    (max (max (max n₅ n₈) (max n₁₁ n₁₂)) 64) fun n hn f hf => ?_
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨⟨a5, a8⟩, a11, a12⟩, a64⟩ := hn
  have q1 := Aux.g2_lowCost_mono (min_le_left _ _) hf
  have hcost := (Aux.g2_lowCost_mono (min_le_right _ _) hf).cost
  have q5 := Aux.g2_lowCost_mono ((min_le_left _ _).trans (min_le_left _ _)) q1
  have q8 := Aux.g2_lowCost_mono ((min_le_left _ _).trans (min_le_right _ _)) q1
  have q11 := Aux.g2_lowCost_mono ((min_le_right _ _).trans (min_le_left _ _)) q1
  have q12 := Aux.g2_lowCost_mono ((min_le_right _ _).trans (min_le_right _ _)) q1
  obtain ⟨⟨C, hC⟩, h5'⟩ := h5 n a5 f q5
  obtain ⟨hch, -⟩ := h5' C hC
  have H8 := h8 n a8 f q8
  have hL := h11 n a11 f q11 C hC
  have hB := h12 n a12 f q12 C hC
  have hp := Aux.g2_pre hC
  obtain ⟨hd, hd1⟩ := Aux.g2_large 4 (by omega : _ ≤ n) (by norm_num)
  choose M hM using fun s => Aux.g2_exists_minterm ((hch C.m le_rfl).2) hf.monotone s
  set B := Finset.univ.filter fun i => C.BeforeFinalRun i with hBdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr8 : (8 : ℝ) ≤ Real.sqrt n := by exact_mod_cast Aux.g2_sqrt_ge (by omega : 8 * 8 ≤ n)
  have hr2 := Aux.g2_sq n
  have hdr := Aux.g2_cutoff_le n
  rw [Aux.g2_rpow] at hcost
  have b1 : (B.card : ℝ) * (c * n) ≤ 6 * graphR f := by
    have h1 := Aux.g2_before_sum hp hM B
    have h2 : (B.card : ℝ) * (c * n) ≤ ((∑ i ∈ B, {e | e ∈ (M (!C.sign i)).edgeSet ∧
        ∃ u ∈ C.block i, ∃ w ∈ C.terminal, e = s(u, w)}.ncard : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul]
      push_cast
      exact Finset.card_nsmul_le_sum _ _ _ fun i hi => hB i (Finset.mem_filter.1 hi).2 _ (hM _)
    exact h2.trans (by exact_mod_cast h1)
  have b2 : (B.card : ℝ) * cutoff n ≤ n / 16 := by
    have h1 : (B.card : ℝ) * (c * n) ≤ (Real.sqrt n / 32) * (c * n) := by
      refine b1.trans ?_
      nlinarith
    have h2 : (B.card : ℝ) ≤ Real.sqrt n / 32 := le_of_mul_le_mul_right h1 (by positivity)
    calc (B.card : ℝ) * cutoff n ≤ (Real.sqrt n / 32) * (2 * Real.sqrt n) := by
          gcongr; linarith
      _ = n / 16 := by linarith [hr2]
  have b3 := Aux.g2_cover hp
  have b4 : (n : ℝ) ≤ C.terminal.card + (∑ i with cutoff n < (C.block i).card, ((C.block i).card : ℝ)) +
      B.card * cutoff n + (Aux.g2_Sf C).card := by exact_mod_cast b3
  have b5 : 2 * C.terminal.card ≤ n := by
    have := hC.stops
    have : C.terminal.card ≤ n := Aux.g2_rem_card_le _
    omega
  have b6 : 2 * (C.terminal.card : ℝ) ≤ n := by exact_mod_cast b5
  have b7 : n ≤ 4 * (Aux.g2_Sf C).card := by
    have : (n : ℝ) ≤ 4 * (Aux.g2_Sf C).card := by linarith
    exact_mod_cast this
  exact Aux.g2_final hp hf.property hf.monotone H8 (fun i hi => (hch i hi).2) hd1 (by omega) b7
