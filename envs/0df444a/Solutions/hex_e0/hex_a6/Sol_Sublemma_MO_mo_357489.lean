-- Prove2me | solution 1 for Sublemma.MO.mo_357489
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:10.124408+00:00
-- url     : https://prove2.me/submissions/802b4851-1ff6-4f48-805e-e342edf83f24

import Mathlib
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Logic.Relation
import Definitions.hex_48.hex_57.Def_Sublemma_Rem_mo_357489

set_option autoImplicit false

open Problem
open Filter Topology
universe u v

open scoped BigOperators
namespace MO357489
theorem card_union_le {X J : Type} [Fintype J] (bad : J → X → Prop)
    [Fintype {x : X // ∃ j, bad j x}] [∀ j, Fintype {x : X // bad j x}] :
    Fintype.card {x : X // ∃ j, bad j x} ≤ ∑ j : J, Fintype.card {x : X // bad j x} := by
  classical
  let f : {x : X // ∃ j, bad j x} → Σ j : J, {x : X // bad j x} :=
    fun x => ⟨Classical.choose x.property, ⟨x.val, Classical.choose_spec x.property⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : Σ j : J, {x : X // bad j x} => z.2.val) h
  rw [← Fintype.card_sigma]
  exact Fintype.card_le_of_injective f hf
end MO357489
namespace MO357489
variable {S : Type u}
def eval (m : S → S → S) (head : S) : List S → S
 | [] => head
 | x :: xs => eval m (m head x) xs
theorem eval_shift (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (x y : S) (xs : List S) :
    eval m (m x y) xs = m x (eval m y xs) := by
  induction xs generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    change eval m (m (m x y) z) zs = m x (eval m (m y z) zs)
    rw [assoc x y z, ih]
theorem eval_join (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (x y : S) (xs ys : List S) :
    eval m x (xs ++ y :: ys) = m (eval m x xs) (eval m y ys) := by
  induction xs generalizing x with
  | nil =>
    change eval m (m x y) ys = m x (eval m y ys)
    exact eval_shift m assoc x y ys
  | cons z zs ih =>
    change eval m (m x z) (zs ++ y :: ys) = m (eval m (m x z) zs) (eval m y ys)
    exact ih (m x z)
theorem eval_eq_of_cover (m₁ m₂ : S → S → S)
    (assoc₁ : ∀ x y z, m₁ (m₁ x y) z = m₁ x (m₁ y z))
    (assoc₂ : ∀ x y z, m₂ (m₂ x y) z = m₂ x (m₂ y z))
    (G R : S → Prop) (hsub : ∀ x, R x → G x)
    (core : ∀ x y, G x → G y → m₁ x y = m₂ x y)
    (side : ∀ x z, R x → ¬G z → m₁ x z = m₂ x z)
    (cover : ∀ x y, G x → G y → ¬G (m₁ x y) →
      ∃ u v, R u ∧ G v ∧ m₁ u v = m₁ x y)
    (x : S) (xs : List S) (hx : G x) (hxs : ∀ s, s ∈ xs → G s) :
    eval m₁ x xs = eval m₂ x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hy : G y := hxs y (by simp)
    have hys : ∀ s, s ∈ ys → G s := by
      intro s hs
      exact hxs s (by simp [hs])
    have hxy := core x y hx hy
    change eval m₁ (m₁ x y) ys = eval m₂ (m₂ x y) ys
    by_cases hp : G (m₁ x y)
    · rw [← hxy]
      exact ih (m₁ x y) hp hys
    · obtain ⟨u, v, hu, hv, huv⟩ := cover x y hx hy hp
      have huv₂ : m₂ u v = m₂ x y := by
        rw [← core u v (hsub u hu) hv, huv, hxy]
      have he := ih v hv hys
      have hmix : m₁ u (eval m₂ v ys) = m₂ u (eval m₂ v ys) := by
        by_cases h : G (eval m₂ v ys)
        · exact core u _ (hsub u hu) h
        · exact side u _ hu h
      calc
        eval m₁ (m₁ x y) ys = eval m₁ (m₁ u v) ys := by rw [huv]
        _ = m₁ u (eval m₁ v ys) := eval_shift m₁ assoc₁ u v ys
        _ = m₂ u (eval m₂ v ys) := by rw [he, hmix]
        _ = eval m₂ (m₂ u v) ys := (eval_shift m₂ assoc₂ u v ys).symm
        _ = eval m₂ (m₂ x y) ys := by rw [huv₂]
theorem operations_eq_of_cover (m₁ m₂ : S → S → S)
    (assoc₁ : ∀ x y z, m₁ (m₁ x y) z = m₁ x (m₁ y z))
    (assoc₂ : ∀ x y z, m₂ (m₂ x y) z = m₂ x (m₂ y z))
    (G R : S → Prop) (hsub : ∀ x, R x → G x)
    (core : ∀ x y, G x → G y → m₁ x y = m₂ x y)
    (side : ∀ x z, R x → ¬G z → m₁ x z = m₂ x z)
    (cover : ∀ x y, G x → G y → ¬G (m₁ x y) →
      ∃ u v, R u ∧ G v ∧ m₁ u v = m₁ x y)
    (generates : ∀ x, ∃ u us, G u ∧ (∀ s, s ∈ us → G s) ∧ eval m₁ u us = x)
    (x y : S) : m₁ x y = m₂ x y := by
  obtain ⟨u, us, hu, hus, hxu⟩ := generates x
  obtain ⟨v, vs, hv, hvs, hyv⟩ := generates y
  have hu₂ := eval_eq_of_cover m₁ m₂ assoc₁ assoc₂ G R hsub core side cover u us hu hus
  have hv₂ := eval_eq_of_cover m₁ m₂ assoc₁ assoc₂ G R hsub core side cover v vs hv hvs
  have hj : ∀ s, s ∈ us ++ v :: vs → G s := by
    intro s hs
    rw [List.mem_append] at hs
    rcases hs with h | h
    · exact hus s h
    · rw [List.mem_cons] at h
      rcases h with h | h
      · subst s
        exact hv
      · exact hvs s h
  have hc := eval_eq_of_cover m₁ m₂ assoc₁ assoc₂ G R hsub core side cover u (us ++ v :: vs) hu hj
  rw [eval_join m₁ assoc₁, eval_join m₂ assoc₂] at hc
  rw [← hu₂, ← hv₂, hxu, hyv] at hc
  exact hc
end MO357489
namespace MO357489
variable {S : Type u} {V : Type v}
inductive Walk (E : V → V → Prop) : V → V → Prop where
 | refl (x : V) : Walk E x x
 | extend {x y z : V} : (E x y ∨ E y x) → Walk E y z → Walk E x z
theorem Walk.same {E : V → V → Prop} {F : V → S}
    (edge : ∀ x y, E x y → F x = F y)
    {x y : V} (w : Walk E x y) : F x = F y := by
  induction w with
  | refl x => rfl
  | @extend x y z h wz ih =>
    rcases h with h | h
    · exact (edge x y h).trans ih
    · exact (edge y x h).symm.trans ih
def pivotEdge (m : S → S → S) (p : S) (I : S → Prop) :
    Sum S S → Sum S S → Prop
 | .inl x, .inr y => ∃ b, I b ∧ m b p = x ∧ m p b = y
 | _, _ => False
def pivotValue (m : S → S → S) (p : S) : Sum S S → S
 | .inl d => m p d
 | .inr d => m d p
theorem pivotEdge_values_agree (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (p : S) (I : S → Prop) (x y : Sum S S)
    (h : pivotEdge m p I x y) : pivotValue m p x = pivotValue m p y := by
  cases x <;> cases y <;> simp only [pivotEdge, pivotValue] at h ⊢
  all_goals try exact False.elim h
  obtain ⟨b, _, h₁, h₂⟩ := h
  rw [← h₁, ← h₂, assoc]
theorem connected_pivot_constant (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (I D : S → Prop) (p d₀ : S)
    (hl : ∀ d, D d → Walk (pivotEdge m p I) (.inl d₀) (.inl d))
    (hr : ∀ d, D d → Walk (pivotEdge m p I) (.inl d₀) (.inr d)) :
    ∃ e, (∀ d, D d → m p d = e) ∧ (∀ d, D d → m d p = e) := by
  refine ⟨m p d₀, ?_, ?_⟩
  · intro d hd
    exact ((hl d hd).same (pivotEdge_values_agree m assoc p I)).symm
  · intro d hd
    exact ((hr d hd).same (pivotEdge_values_agree m assoc p I)).symm
theorem propagate_left (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (D Q : S → Prop) (x e : S)
    (right : ∀ p d, Q p → D d → m d p = e)
    (cover : ∀ d, D d → ∃ b p, Q p ∧ D (m x b) ∧ m b p = d) :
    ∀ d, D d → m x d = e := by
  intro d hd
  obtain ⟨b, p, hp, hxb, heq⟩ := cover d hd
  rw [← heq, ← assoc, right p (m x b) hp hxb]
theorem propagate_right (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (D Q : S → Prop) (x e : S)
    (left : ∀ p d, Q p → D d → m p d = e)
    (cover : ∀ d, D d → ∃ b p, Q p ∧ D (m b x) ∧ m p b = d) :
    ∀ d, D d → m d x = e := by
  intro d hd
  obtain ⟨b, p, hp, hbx, heq⟩ := cover d hd
  rw [← heq, assoc, left p (m b x) hp hbx]
theorem left_mark_forces_row (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (D : S → Prop) (x y e : S)
    (mark : m x y = x) (left : ∀ d, D d → m x d = e) :
    ∀ z, D (m y z) → m x z = e := by
  intro z hz
  calc
    m x z = m (m x y) z := by rw [mark]
    _ = m x (m y z) := assoc x y z
    _ = e := left _ hz
theorem right_mark_forces_column (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (D : S → Prop) (x y e : S)
    (mark : m x y = y) (right : ∀ d, D d → m d y = e) :
    ∀ z, D (m z x) → m z y = e := by
  intro z hz
  calc
    m z y = m z (m x y) := by rw [mark]
    _ = m (m z x) y := (assoc z x y).symm
    _ = e := right _ hz
theorem triples_eq_of_all_mixed (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (G : S → Prop) (e : S) (he : ¬G e)
    (coreB : ∀ x y, G x → G y → ¬G (m x y))
    (onto : ∀ b, ¬G b → ∃ x y, G x ∧ G y ∧ m x y = b)
    (left : ∀ g b, G g → ¬G b → m g b = e)
    (right : ∀ g b, G g → ¬G b → m b g = e)
    (x y z : S) : m (m x y) z = e := by
  have bb : ∀ b c, ¬G b → ¬G c → m b c = e := by
    intro b c hb hc
    obtain ⟨g, h, hg, hh, hgh⟩ := onto b hb
    rw [← hgh, assoc, left h c hh hc, left g e hg he]
  have mix : ∀ b c, ¬G b → m b c = e := by
    intro b c hb
    by_cases hc : G c
    · exact right c b hc hb
    · exact bb b c hb hc
  apply mix
  by_cases hx : G x <;> by_cases hy : G y
  · exact coreB x y hx hy
  · rw [left x y hx hy]
    exact he
  · rw [right y x hy hx]
    exact he
  · rw [bb x y hx hy]
    exact he
end MO357489
namespace MO357489
variable {S : Type u}
def Generates (m : S → S → S) (G : S → Prop) : Prop :=
  ∀ s, ∃ x xs, G x ∧ (∀ y, y ∈ xs → G y) ∧ eval m x xs = s
def ClosedFor (m : S → S → S) (P : S → Prop) : Prop :=
  ∀ x y, P x → P y → P (m x y)
def GeneratesByClosure (m : S → S → S) (G : S → Prop) : Prop :=
  ∀ P : S → Prop, ClosedFor m P → (∀ x, G x → P x) → ∀ x, P x
theorem eval_closed (m : S → S → S) (P : S → Prop) (closed : ClosedFor m P)
    (x : S) (xs : List S) (hx : P x) (hxs : ∀ y, y ∈ xs → P y) :
    P (eval m x xs) := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    change P (eval m (m x y) ys)
    apply ih (m x y) (closed x y hx (hxs y (by simp)))
    intro y hy
    exact hxs y (by simp [hy])
theorem Generates.byClosure {m : S → S → S} {G : S → Prop}
    (h : Generates m G) : GeneratesByClosure m G := by
  intro P hP hG x
  obtain ⟨v, vs, hv, hvs, hval⟩ := h x
  rw [← hval]
  exact eval_closed m P hP v vs (hG v hv) (fun y hy => hG y (hvs y hy))
theorem GeneratesByClosure.byWords {m : S → S → S}
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    {G : S → Prop} (h : GeneratesByClosure m G) : Generates m G := by
  let P := fun s => ∃ x xs, G x ∧ (∀ y, y ∈ xs → G y) ∧ eval m x xs = s
  apply h P
  · intro u v hu hv
    obtain ⟨x, xs, hx, hxs, hu⟩ := hu
    obtain ⟨y, ys, hy, hys, hv⟩ := hv
    refine ⟨x, xs ++ y :: ys, hx, ?_, ?_⟩
    · intro s hs
      rw [List.mem_append] at hs
      rcases hs with h | h
      · exact hxs s h
      · rw [List.mem_cons] at h
        rcases h with h | h
        · subst s
          exact hy
        · exact hys s h
    · rw [eval_join m assoc, hu, hv]
  · intro x hx
    exact ⟨x, [], hx, by simp, rfl⟩
theorem core_endpoint_or_outside (m : S → S → S) (G : S → Prop)
    (hgen : GeneratesByClosure m G)
    (essential : ∀ g, G g → ¬ GeneratesByClosure m (fun x => G x ∧ x ≠ g))
    (x y : S) (hx : G x) (hy : G y) :
    m x y = x ∨ m x y = y ∨ ¬G (m x y) := by
  by_cases h₁ : m x y = x
  · exact Or.inl h₁
  by_cases h₂ : m x y = y
  · exact Or.inr (Or.inl h₂)
  right; right
  intro hxy
  apply essential _ hxy
  intro P hP hrest s
  apply hgen P hP _ s
  intro z hz
  by_cases h : z = m x y
  · rw [h]
    exact hP x y (hrest x ⟨hx, fun eq => h₁ eq.symm⟩)
      (hrest y ⟨hy, fun eq => h₂ eq.symm⟩)
  · exact hrest z ⟨hz, h⟩
theorem square_marker_excludes_generator_value (m : S → S → S) (G : S → Prop)
    (hgen : GeneratesByClosure m G)
    (essential : ∀ g, G g → ¬ GeneratesByClosure m (fun x => G x ∧ x ≠ g))
    (x e : S) (hx : G x) (hxe : x ≠ e) (htriple : m (m x x) x = e) :
    ¬G e := by
  intro he
  apply essential e he
  intro P hP hrest s
  apply hgen P hP _ s
  intro z hz
  by_cases h : z = e
  · rw [h, ← htriple]
    have hPx := hrest x ⟨hx, hxe⟩
    exact hP _ _ (hP _ _ hPx hPx) hPx
  · exact hrest z ⟨hz, h⟩
theorem row_equivalence_forces_anchor_image (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (g x r y : S) (h : m g x = m g r) :
    m g (m x y) = m g (m r y) := by
  rw [← assoc, h, assoc]
theorem marker_forces_small_alphabet (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (G : S → Prop) (x y z : S)
    (core : m y z = y ∨ m y z = z ∨ ¬G (m y z))
    (mark : m x y = x) (light : m y z ≠ z) :
    m x z = x ∨ ∃ b, ¬G b ∧ m x z = m x b := by
  have h : m x z = m x (m y z) := by
    rw [← assoc, mark]
  rcases core with h₁ | h₂ | h₃
  · left
    rw [h, h₁, mark]
  · exact False.elim (light h₂)
  · exact Or.inr ⟨m y z, h₃, h⟩
end MO357489
namespace MO357489
variable {S : Type u}
def nilTable (G : S → Prop) [DecidablePred G] (f : S → S → S) (e : S)
    (x y : S) : S :=
  if G x ∧ G y then f x y else e
theorem nilTable_double_outside (G : S → Prop) [DecidablePred G]
    (f : S → S → S) (e : S) (he : ¬G e)
    (hf : ∀ x y, G x → G y → ¬G (f x y)) (x y : S) :
    ¬G (nilTable G f e x y) := by
  unfold nilTable
  split
  · rename_i h
    exact hf x y h.1 h.2
  · exact he
theorem nilTable_associative (G : S → Prop) [DecidablePred G]
    (f : S → S → S) (e : S) (he : ¬G e)
    (hf : ∀ x y, G x → G y → ¬G (f x y)) (x y z : S) :
    nilTable G f e (nilTable G f e x y) z =
      nilTable G f e x (nilTable G f e y z) := by
  have hxy := nilTable_double_outside G f e he hf x y
  have hyz := nilTable_double_outside G f e he hf y z
  unfold nilTable at *
  simp [hxy, hyz]
theorem nilTable_triples_eq (G : S → Prop) [DecidablePred G]
    (f : S → S → S) (e : S) (he : ¬G e)
    (hf : ∀ x y, G x → G y → ¬G (f x y)) (x y z : S) :
    nilTable G f e (nilTable G f e x y) z = e := by
  have hxy := nilTable_double_outside G f e he hf x y
  unfold nilTable at *
  simp [hxy]
theorem nilTable_exact_square (G : S → Prop) [DecidablePred G]
    (f : S → S → S) (e : S) (he : ¬G e)
    (hf : ∀ x y, G x → G y → ¬G (f x y))
    (surj : ∀ b, ¬G b → ∃ x y, G x ∧ G y ∧ f x y = b) (b : S) :
    (∃ x y, nilTable G f e x y = b) ↔ ¬G b := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [← h]
    exact nilTable_double_outside G f e he hf x y
  · intro hb
    obtain ⟨x, y, hx, hy, h⟩ := surj b hb
    exact ⟨x, y, by simp [nilTable, hx, hy, h]⟩
theorem nilTable_generates (G : S → Prop) [DecidablePred G]
    (f : S → S → S) (e : S)
    (surj : ∀ b, ¬G b → ∃ x y, G x ∧ G y ∧ f x y = b) :
    Generates (nilTable G f e) G := by
  intro b
  by_cases hb : G b
  · exact ⟨b, [], hb, by simp, rfl⟩
  · obtain ⟨x, y, hx, hy, h⟩ := surj b hb
    refine ⟨x, [y], hx, ?_, ?_⟩
    · intro w hw
      have hh : w = y := by simpa using hw
      exact hh ▸ hy
    · simp [eval, nilTable, hx, hy, h]
theorem eval_nontrivial_word_is_product (m : S → S → S) (x y : S) (xs : List S) :
    ∃ a b, m a b = eval m x (y :: xs) := by
  induction xs generalizing x y with
  | nil => exact ⟨x, y, rfl⟩
  | cons z zs ih =>
    exact ih (m x y) z
theorem outside_square_indispensable (m : S → S → S) (G H : S → Prop)
    (hprod : ∀ x y, ¬G (m x y)) (hgen : Generates m H) :
    ∀ s, G s → H s := by
  intro s hs
  obtain ⟨x, xs, hx, _, heq⟩ := hgen s
  cases xs with
  | nil =>
    change x = s at heq
    exact heq ▸ hx
  | cons y ys =>
    obtain ⟨u, v, h⟩ := eval_nontrivial_word_is_product m x y ys
    exact False.elim ((hprod u v) ((h.trans heq).symm ▸ hs))
theorem equivariant_extension_unique {X Y : Type} (step : X → X) (out : Y → Y)
    (R : X → Prop) (F H : X → Y)
    (hF : ∀ x, F (step x) = out (F x))
    (hH : ∀ x, H (step x) = out (H x))
    (it : Nat → X → X)
    (zero : ∀ x, it 0 x = x)
    (succ : ∀ k x, it (k+1) x = step (it k x))
    (cover : ∀ x, ∃ r k, R r ∧ it k r = x)
    (agree : ∀ x, R x → F x = H x) : F = H := by
  have same : ∀ k x, R x → F (it k x) = H (it k x) := by
    intro k x hx
    induction k with
    | zero => simpa [zero] using agree x hx
    | succ k ih => rw [succ, hF, hH, ih]
  funext x
  obtain ⟨r, k, hr, h⟩ := cover x
  rw [← h]
  exact same k r hr
theorem moved_grid_lower_bound (a r : Nat) (h : r ≤ a) :
    a * r ≤ a * a - (a - r) * (a - r) := by
  have hr : a - r + r = a := Nat.sub_add_cancel h
  have hn : a * a = (a-r)*(a-r) + r*(a-r) + a*r := by
    have h' : a*(a-r) = (a-r)*(a-r) + r*(a-r) := by
      calc
        a*(a-r) = ((a-r)+r)*(a-r) := congrArg (fun x : Nat => x*(a-r)) hr.symm
        _ = _ := Nat.add_mul _ _ _
    calc
      a*a = a*((a-r)+r) := congrArg (fun x : Nat => a*x) hr.symm
      _ = a*(a-r)+a*r := Nat.mul_add _ _ _
      _ = _ := by rw [h']
  omega
end MO357489
namespace MO357489
variable {S : Type u}
theorem align_pivots (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (D I Q : S → Prop) (values : S → S) (anchor d₀ : S)
    (clean : ∀ b, I b → D (m anchor b))
    (column : ∀ p, Q p → ∃ b, I b ∧ m b p = d₀)
    (right : ∀ p d, Q p → D d → m d p = values p) :
    ∀ p, Q p → values p = m anchor d₀ := by
  intro p hp
  obtain ⟨b, hb, he⟩ := column p hp
  calc
    values p = m (m anchor b) p := (right p _ hp (clean b hb)).symm
    _ = m anchor (m b p) := assoc anchor b p
    _ = m anchor d₀ := by rw [he]
theorem generic_core_triples
    (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (G Q : S → Prop) (e : S)
    (hgen : GeneratesByClosure m G)
    (essential : ∀ g, G g → ¬ GeneratesByClosure m (fun x => G x ∧ x ≠ g))
    (alternate : ∀ g, G g → ∃ x, G x ∧ x ≠ g)
    (leftP : ∀ p d, Q p → ¬G d → m p d = e)
    (rightP : ∀ p d, Q p → ¬G d → m d p = e)
    (leftCover : ∀ x d, G x → ¬G d →
      ∃ b p, Q p ∧ ¬G (m x b) ∧ m b p = d)
    (rightCover : ∀ x d, G x → ¬G d →
      ∃ b p, Q p ∧ ¬G (m b x) ∧ m p b = d)
    (row : ∀ x y, G x → G y → ¬ (∀ z, ¬G (m y z) → m x z = e))
    (col : ∀ x y, G x → G y → ¬ (∀ z, ¬G (m z x) → m z y = e))
    (onto : ∀ b, ¬G b → ∃ x y, G x ∧ G y ∧ m x y = b)
    (x y z : S) : m (m x y) z = e := by
  have leftAll : ∀ x d, G x → ¬G d → m x d = e := by
    intro x d hx
    exact propagate_left m assoc (fun z => ¬G z) Q x e rightP (leftCover x · hx) d
  have rightAll : ∀ x d, G x → ¬G d → m d x = e := by
    intro x d hx
    exact propagate_right m assoc (fun z => ¬G z) Q x e leftP (rightCover x · hx) d
  have coreB : ∀ x y, G x → G y → ¬G (m x y) := by
    intro x y hx hy
    rcases core_endpoint_or_outside m G hgen essential x y hx hy with h | h | h
    · exact False.elim (row x y hx hy
        (left_mark_forces_row m assoc (fun z => ¬G z) x y e h (leftAll x · hx)))
    · exact False.elim (col x y hx hy
        (right_mark_forces_column m assoc (fun z => ¬G z) x y e h (rightAll y · hy)))
    · exact h
  have he : ¬G e := by
    intro he
    obtain ⟨g, hg, hge⟩ := alternate e he
    have htriple : m (m g g) g = e := rightAll g (m g g) hg (coreB g g hg hg)
    exact square_marker_excludes_generator_value m G hgen essential g e hg hge htriple he
  exact triples_eq_of_all_mixed m assoc G e he coreB onto leftAll rightAll x y z
end MO357489
namespace MO357489.LargeDefect
open scoped BigOperators
abbrev Palette (q : ℕ) := Fin (q + 2)
abbrev Omitted (q δ : ℕ) := ↥((Finset.univ : Finset (Fin q)).powersetCard δ)
theorem one_omission_count {G : Type} [Fintype G] {q δ : ℕ}
    (J : Omitted q δ) :
    letI : Fintype {f : G → Palette q // ∀ i c, c ∈ J.val → f i ≠ Fin.castAdd 2 c} := Fintype.ofFinite _
    Fintype.card {f : G → Palette q // ∀ i c, c ∈ J.val → f i ≠ Fin.castAdd 2 c} =
      (q+2-δ)^Fintype.card G := by
  classical
  let A : Finset (Palette q) := J.val.map ⟨Fin.castAdd 2, Fin.castAdd_injective q 2⟩
  let Good (x : Palette q) := x ∉ A
  let Ev := {f : G → Palette q // ∀ i c, c ∈ J.val → f i ≠ Fin.castAdd 2 c}
  letI : Fintype Ev := Fintype.ofFinite _
  let E : Ev ≃ (G → {x // Good x}) :=
    { toFun := fun f i => ⟨f.val i, by
        intro h
        obtain ⟨c,hc,he⟩ := Finset.mem_map.mp h
        exact f.property i c hc he.symm⟩
      invFun := fun f => ⟨fun i => (f i).val, by
        intro i c hc he
        exact (f i).property (Finset.mem_map.mpr ⟨c,hc,he.symm⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : Fintype.card {x // Good x} = q+2-δ := by
    change Fintype.card {x : Palette q // ¬ x ∈ A} = _
    rw [Fintype.card_subtype_compl (fun x : Palette q => x ∈ A), Fintype.card_fin]
    have hA : Fintype.card {x : Palette q // x ∈ A} = δ := by
      exact (Fintype.card_coe A).trans ((Finset.card_map _).trans
        (Finset.mem_powersetCard.mp J.property).2)
    rw [hA]
  rw [Fintype.card_congr E, Fintype.card_fun, hc]
def RowBad {G : Type} (q δ : ℕ) (f : G → Palette q) : Prop :=
  ∃ J : Omitted q δ, ∀ i c, c ∈ J.val → f i ≠ Fin.castAdd 2 c
theorem row_union_count {G : Type} [Fintype G] (q δ : ℕ) :
    letI : Fintype {f : G → Palette q // RowBad q δ f} := Fintype.ofFinite _
    Fintype.card {f : G → Palette q // RowBad q δ f} ≤
      q.choose δ * (q+2-δ)^Fintype.card G := by
  classical
  let bad (J : Omitted q δ) (f : G → Palette q) :=
    ∀ i c, c ∈ J.val → f i ≠ Fin.castAdd 2 c
  let (J : Omitted q δ) : Fintype {f // bad J f} := Fintype.ofFinite _
  apply (@card_union_le (G → Palette q) (Omitted q δ) _ bad (Fintype.ofFinite _) (fun _ => Fintype.ofFinite _)).trans_eq
  have h (J : Omitted q δ) :
      Fintype.card {f // bad J f} = (q+2-δ)^Fintype.card G := one_omission_count (G := G) J
  simp_rw [h]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  congr 1
  change Fintype.card (↥((Finset.univ : Finset (Fin q)).powersetCard δ)) = _
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
theorem all_rows_defect_count {G : Type} [Fintype G] (q δ : ℕ) :
    letI : Fintype {f : G → G → Palette q // ∀ x, RowBad q δ (f x)} := Fintype.ofFinite _
    Fintype.card {f : G → G → Palette q // ∀ x, RowBad q δ (f x)} ≤
      (q.choose δ * (q+2-δ)^Fintype.card G)^Fintype.card G := by
  classical
  letI : Fintype {f : G → Palette q // RowBad q δ f} := Fintype.ofFinite _
  letI : Fintype {f : G → G → Palette q // ∀ x, RowBad q δ (f x)} := Fintype.ofFinite _
  let E : {f : G → G → Palette q // ∀ x, RowBad q δ (f x)} ≃
      (G → {f : G → Palette q // RowBad q δ f}) :=
    ⟨fun f i => ⟨f.val i,f.property i⟩, fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr E, Fintype.card_fun]
  exact Nat.pow_le_pow_left (row_union_count q δ) _
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem row_cover_with_defect {G D : Type} [DecidableEq G] [Fintype D] [DecidableEq D]
    (coverage : G → Finset D) (all : ∀ d, ∃ g, d ∈ coverage g) (anchor : G) :
    ∃ R : Finset G, R.card ≤ Fintype.card D - (coverage anchor).card + 1 ∧
      ∀ d, ∃ g ∈ R, d ∈ coverage g := by
  classical
  choose sel hsel using all
  let missing := (Finset.univ : Finset D) \ coverage anchor
  let R := insert anchor (missing.image sel)
  refine ⟨R, ?_, ?_⟩
  · have hsame : missing.card = Fintype.card D - (coverage anchor).card := by
      change ((Finset.univ : Finset D) \ coverage anchor).card = _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    calc
      R.card ≤ (missing.image sel).card + 1 := Finset.card_insert_le _ _
      _ ≤ missing.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = _ := by rw [hsame]
  · intro d
    by_cases h : d ∈ coverage anchor
    · exact ⟨anchor, Finset.mem_insert_self _ _, h⟩
    · refine ⟨sel d, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d,?_,rfl⟩), hsel d⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
end MO357489.LargeDefect
namespace MO357489.LargeDefect
def decode {G B : Type} (q : ℕ) (d : Fin q ↪ B) (x y : G) (tag : Palette q) : G ⊕ B :=
  if h : tag.val < q then .inr (d ⟨tag.val,h⟩)
  else if tag.val = q then .inl x else .inl y
theorem fixed_core_completion_count {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (q : ℕ) (d : Fin q ↪ B) (f : G → G → Palette q) (R : Finset G)
    (hR : ∀ c : Fin q, ∃ x ∈ R, ∃ y, f x y = Fin.castAdd 2 c) :
    letI : Fintype {m : (G ⊕ B) → (G ⊕ B) → (G ⊕ B) //
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      Generates m (fun s => ∃ x : G, s = Sum.inl x) ∧
      (∀ x y, m (.inl x) (.inl y) = decode q d x y (f x y))} := Fintype.ofFinite _
    Fintype.card {m : (G ⊕ B) → (G ⊕ B) → (G ⊕ B) //
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      Generates m (fun s => ∃ x : G, s = Sum.inl x) ∧
      (∀ x y, m (.inl x) (.inl y) = decode q d x y (f x y))} ≤
      (Fintype.card G + Fintype.card B)^(R.card * Fintype.card B) := by
  classical
  let A := {m : (G ⊕ B) → (G ⊕ B) → (G ⊕ B) //
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      Generates m (fun s => ∃ x : G, s = Sum.inl x) ∧
      (∀ x y, m (.inl x) (.inl y) = decode q d x y (f x y))}
  letI : Fintype A := Fintype.ofFinite _
  let ext : A → ((↥R) × B → G ⊕ B) := fun m (r,b) => m.val (.inl r.val) (.inr b)
  let Gen : G ⊕ B → Prop := fun s => ∃ g : G, s = Sum.inl g
  let Anchor : G ⊕ B → Prop := fun s => ∃ g ∈ R, s = Sum.inl g
  have inj : Function.Injective ext := by
    intro m n he
    have hsub : ∀ x, Anchor x → Gen x := by rintro _ ⟨g,_,rfl⟩; exact ⟨g,rfl⟩
    have hcore : ∀ x y, Gen x → Gen y → m.val x y = n.val x y := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      rw [m.property.2.2,n.property.2.2]
    have hside : ∀ x z, Anchor x → ¬Gen z → m.val x z = n.val x z := by
      rintro _ z ⟨x,hx,rfl⟩ hz
      cases z with
      | inl g => exact False.elim (hz ⟨g,rfl⟩)
      | inr b => exact congrFun he (⟨x,hx⟩,b)
    have hcover : ∀ x y, Gen x → Gen y → ¬ Gen (m.val x y) →
        ∃ u v, Anchor u ∧ Gen v ∧ m.val u v = m.val x y := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hbad
      have hm := m.property.2.2 x y
      rw [hm] at hbad ⊢
      by_cases hq : (f x y).val < q
      · obtain ⟨r,hr,t,ht⟩ := hR ⟨(f x y).val,hq⟩
        refine ⟨.inl r,.inl t,⟨r,hr,rfl⟩,⟨t,rfl⟩,?_⟩
        rw [m.property.2.2,ht,decode,dif_pos (by simpa using hq), decode,dif_pos hq]
        rfl
      · unfold decode at hbad
        rw [dif_neg hq] at hbad
        split at hbad <;> exact False.elim (hbad ⟨_,rfl⟩)
    apply Subtype.ext
    funext x y
    exact operations_eq_of_cover m.val n.val m.property.1 n.property.1 Gen Anchor
      hsub hcore hside hcover m.property.2.1 x y
  have h := Fintype.card_le_of_injective ext inj
  rwa [Fintype.card_fun,Fintype.card_prod,Fintype.card_sum,Fintype.card_coe] at h
end MO357489.LargeDefect
namespace MO357489.LargeDefect
noncomputable def rowColors {G : Type} [Fintype G] (q : ℕ) (f : G → G → Palette q) (x : G) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun c => ∃ y, f x y = Fin.castAdd 2 c)
@[simp] theorem mem_rowColors {G : Type} [Fintype G] (q : ℕ)
    (f : G → G → Palette q) (x : G) (c : Fin q) :
    c ∈ rowColors q f x ↔ ∃ y, f x y = Fin.castAdd 2 c := by
  classical
  simp [rowColors]
def RankExact {G : Type} [Fintype G] (q δ : ℕ) (f : G → G → Palette q) : Prop :=
  (∀ c : Fin q, ∃ x y, f x y = Fin.castAdd 2 c) ∧
  (∀ x, δ + (rowColors q f x).card ≤ q) ∧
  ∃ x, δ + (rowColors q f x).card = q
theorem rank_forces_bad_row {G : Type} [Fintype G] (q δ : ℕ) (f : G → G → Palette q)
    (h : RankExact q δ f) (x : G) : RowBad q δ (f x) := by
  classical
  let miss := Finset.univ \ rowColors q f x
  have hm : miss.card = q - (rowColors q f x).card := by
    dsimp [miss]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq (show δ ≤ miss.card by rw [hm]; have := h.2.1 x; omega)
  refine ⟨⟨J, by simp [Finset.mem_powersetCard,hcard]⟩, ?_⟩
  intro i c hc he
  exact (Finset.mem_sdiff.mp (hJ hc)).2 ((mem_rowColors q f x c).2 ⟨i,he⟩)
theorem exact_rank_cover {G : Type} [Fintype G] [DecidableEq G] (q δ : ℕ)
    (f : G → G → Palette q) (h : RankExact q δ f) :
    ∃ R : Finset G, R.card ≤ δ+1 ∧ ∀ c : Fin q, ∃ x ∈ R, ∃ y, f x y = Fin.castAdd 2 c := by
  obtain ⟨g,hg⟩ := h.2.2
  have hall (c : Fin q) : ∃ x, c ∈ rowColors q f x := by
    obtain ⟨x,y,hxy⟩ := h.1 c
    exact ⟨x,(mem_rowColors q f x c).2 ⟨y,hxy⟩⟩
  obtain ⟨R,hR,hRc⟩ := row_cover_with_defect (rowColors q f) hall g
  rw [Fintype.card_fin] at hR
  refine ⟨R, by omega, ?_⟩
  intro c
  obtain ⟨x,hx,hy⟩ := hRc c
  exact ⟨x,hx,(mem_rowColors q f x c).1 hy⟩
end MO357489.LargeDefect
namespace MO357489.LargeDefect
abbrev Completion {G B : Type} (q : ℕ) (d : Fin q ↪ B) (f : G → G → Palette q) :=
  {m : (G ⊕ B) → (G ⊕ B) → (G ⊕ B) //
    (∀ x y z, m (m x y) z = m x (m y z)) ∧
    Generates m (fun s => ∃ x : G, s = Sum.inl x) ∧
    (∀ x y, m (.inl x) (.inl y) = decode q d x y (f x y))}
abbrev RankCore (G : Type) [Fintype G] (q δ : ℕ) := {f : G → G → Palette q // RankExact q δ f}
theorem fixed_palette_large_defect_labelled_count {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] (q δ : ℕ) (d : Fin q ↪ B) :
    letI : Fintype (Σ f : RankCore G q δ, Completion q d f.val) := Fintype.ofFinite _
    Fintype.card (Σ f : RankCore G q δ, Completion q d f.val) ≤
      (q.choose δ * (q+2-δ)^Fintype.card G)^Fintype.card G *
      (Fintype.card G + Fintype.card B)^((δ+1)*Fintype.card B) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let C := RankCore G q δ
  let K (f : C) := Completion q d f.val
  letI : Fintype C := Fintype.ofFinite _
  letI (f : C) : Fintype (K f) := @Fintype.ofFinite _ (by dsimp [K]; infer_instance)
  letI original : Fintype (Σ f : C, K f) := Fintype.ofFinite _
  letI : Fintype {f : G → G → Palette q // ∀ x, RowBad q δ (f x)} := Fintype.ofFinite _
  have core : Fintype.card C ≤ (q.choose δ*(q+2-δ)^a)^a := by
    let toBad (f : C) : {f : G → G → Palette q // ∀ x, RowBad q δ (f x)} :=
      ⟨f.val, rank_forces_bad_row q δ f.val f.property⟩
    exact (Fintype.card_le_of_injective toBad (fun x y h => Subtype.ext (congrArg (fun (z : {f : G → G → Palette q // ∀ x, RowBad q δ (f x)}) => z.val) h))).trans
      (all_rows_defect_count q δ)
  have fib (f : C) : Fintype.card (K f) ≤ (a+t)^((δ+1)*t) := by
    obtain ⟨R,hR,hRc⟩ := exact_rank_cover q δ f.val f.property
    have hu : Fintype.card (K f) ≤ (a+t)^(R.card*t) := by
      exact fixed_core_completion_count q d f.val R hRc
    have hpos : 0 < a+t := by
      obtain ⟨x,_⟩ := f.property.2.2
      have ha : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨x⟩
      dsimp [a,t]
      omega
    exact hu.trans (Nat.pow_le_pow_right hpos (Nat.mul_le_mul_right t hR))
  have hcard : Fintype.card (Σ f : C, K f) = ∑ f : C, Fintype.card (K f) := by
    let advertised : Fintype (Σ f : C, K f) := Sigma.instFintype
    have hEq : @Fintype.card (Σ f : C, K f) original = @Fintype.card (Σ f : C, K f) advertised :=
      @Fintype.card_congr _ _ original advertised (Equiv.refl _)
    exact hEq.trans (@Fintype.card_sigma C K _ _)
  calc
    _ = ∑ f : C, Fintype.card (K f) := hcard
    _ ≤ ∑ _ : C, (a+t)^((δ+1)*t) := Finset.sum_le_sum (fun f _ => fib f)
    _ = Fintype.card C * (a+t)^((δ+1)*t) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ core
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem enlarged_alphabet_omission_exp (q δ a : ℕ) (hδ : δ ≤ q) :
    ((q+2-δ : ℕ) : ℝ)^a ≤
      ((q : ℝ)+2)^a * Real.exp (-(a : ℝ)*(δ : ℝ)/((q : ℝ)+2)) := by
  let Q := (q : ℝ)+2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hd : (δ : ℝ) ≤ Q := by
    have h' : (δ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hδ
    dsimp [Q]
    linarith
  have hsmall : 0 ≤ 1 - (δ : ℝ)/Q := by
    rw [sub_nonneg, div_le_iff₀ hQ, one_mul]
    exact hd
  have eq : ((q+2-δ : ℕ) : ℝ) = Q*(1-(δ : ℝ)/Q) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    norm_num
    dsimp [Q]
    field_simp
  rw [eq,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (Real.exp (-((δ : ℝ)/Q)))^a :=
      pow_le_pow_left₀ hsmall (Real.one_sub_le_exp_neg _) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem fixed_palette_large_defect_exponential {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] (q δ : ℕ) (hδ : δ ≤ q) (d : Fin q ↪ B) :
    letI : Fintype (Σ f : RankCore G q δ, Completion q d f.val) := Fintype.ofFinite _
    (Fintype.card (Σ f : RankCore G q δ, Completion q d f.val) : ℝ) ≤
      ((q : ℝ)+2)^(Fintype.card G * Fintype.card G) *
      ((q.choose δ : ℝ) * Real.exp (-(Fintype.card G : ℝ)*(δ : ℝ)/((q : ℝ)+2)))^Fintype.card G *
      (Fintype.card G + Fintype.card B : ℝ)^((δ+1)*Fintype.card B) := by
  classical
  letI : Fintype (Σ f : RankCore G q δ, Completion q d f.val) := Fintype.ofFinite _
  have hb := fixed_palette_large_defect_labelled_count q δ d (G := G)
  apply (show (Fintype.card (Σ f : RankCore G q δ, Completion q d f.val) : ℝ) ≤
     ((q.choose δ : ℝ) * ((q+2-δ : ℕ) : ℝ)^Fintype.card G)^Fintype.card G *
       (Fintype.card G + Fintype.card B : ℝ)^((δ+1)*Fintype.card B) by exact_mod_cast hb).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_comm (((q : ℝ)+2)^Fintype.card G), mul_assoc]
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (enlarged_alphabet_omission_exp q δ _ hδ) (by positivity)
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem fixed_palette_trivial_labelled_count {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] (q δ : ℕ) (d : Fin q ↪ B) :
    letI : Fintype (Σ f : RankCore G q δ, Completion q d f.val) := Fintype.ofFinite _
    Fintype.card (Σ f : RankCore G q δ, Completion q d f.val) ≤
      (q+2)^(Fintype.card G * Fintype.card G) *
      (Fintype.card G + Fintype.card B)^((δ+1)*Fintype.card B) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let C := RankCore G q δ
  let K (f : C) := Completion q d f.val
  letI : Fintype C := Fintype.ofFinite _
  letI (f : C) : Fintype (K f) := @Fintype.ofFinite _ (by dsimp [K]; infer_instance)
  letI original : Fintype (Σ f : C, K f) := Fintype.ofFinite _
  letI : Fintype {f : G → G → Palette q // ∀ x, RowBad q δ (f x)} := Fintype.ofFinite _
  have core : Fintype.card C ≤ (q+2)^(a*a) := by
    have he : Fintype.card C ≤ Fintype.card (G → G → Palette q) :=
      Fintype.card_le_of_injective (fun x : C => x.val) Subtype.val_injective
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← pow_mul] at he
    exact he
  have fib (f : C) : Fintype.card (K f) ≤ (a+t)^((δ+1)*t) := by
    obtain ⟨R,hR,hRc⟩ := exact_rank_cover q δ f.val f.property
    have hu : Fintype.card (K f) ≤ (a+t)^(R.card*t) := by
      exact fixed_core_completion_count q d f.val R hRc
    have hpos : 0 < a+t := by
      obtain ⟨x,_⟩ := f.property.2.2
      have ha : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨x⟩
      dsimp [a,t]
      omega
    exact hu.trans (Nat.pow_le_pow_right hpos (Nat.mul_le_mul_right t hR))
  have hcard : Fintype.card (Σ f : C, K f) = ∑ f : C, Fintype.card (K f) := by
    let advertised : Fintype (Σ f : C, K f) := Sigma.instFintype
    have hEq : @Fintype.card (Σ f : C, K f) original = @Fintype.card (Σ f : C, K f) advertised :=
      @Fintype.card_congr _ _ original advertised (Equiv.refl _)
    exact hEq.trans (@Fintype.card_sigma C K _ _)
  calc
    _ = ∑ f : C, Fintype.card (K f) := hcard
    _ ≤ ∑ _ : C, (a+t)^((δ+1)*t) := Finset.sum_le_sum (fun f _ => fib f)
    _ = Fintype.card C * (a+t)^((δ+1)*t) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ core
end MO357489.LargeDefect
namespace MO357489.LargeDefect
open scoped BigOperators
abbrev PaletteChoice (B : Type) [Fintype B] [DecidableEq B] (q : ℕ) :=
  ↥((Finset.univ : Finset B).powersetCard q)
noncomputable def paletteEmbedding {B : Type} [Fintype B] [DecidableEq B]
    {q : ℕ} (D : PaletteChoice B q) : Fin q ↪ B :=
  let eq : Fintype.card (↥D.val) = q := by
    rw [Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp D.property).2
  ((Fintype.equivFinOfCardEq eq).symm.toEmbedding).trans ⟨Subtype.val, Subtype.val_injective⟩
abbrev PaletteData (G B : Type) [Fintype G] [Fintype B] [DecidableEq B] (q δ : ℕ) :=
  Σ D : PaletteChoice B q, Σ f : RankCore G q δ, Completion q (paletteEmbedding D) f.val
theorem palette_aggregation {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (q δ M : ℕ)
    (fib : ∀ D : PaletteChoice B q,
      @Fintype.card (Σ f : RankCore G q δ, Completion q (paletteEmbedding D) f.val) (Fintype.ofFinite _) ≤ M) :
    @Fintype.card (PaletteData G B q δ) (Fintype.ofFinite _) ≤ (Fintype.card B).choose q * M := by
  classical
  let C := PaletteChoice B q
  let X (D : C) := Σ f : RankCore G q δ, Completion q (paletteEmbedding D) f.val
  letI (D : C) : Fintype (X D) := @Fintype.ofFinite _ (by dsimp [X]; infer_instance)
  let orig : Fintype (Σ D : C, X D) := Fintype.ofFinite _
  let adv : Fintype (Σ D : C, X D) := Sigma.instFintype
  change @Fintype.card (Σ D : C, X D) orig ≤ (Fintype.card B).choose q * M
  have hc : Fintype.card C = (Fintype.card B).choose q := by
    dsimp [C,PaletteChoice]
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
  have he : @Fintype.card (Σ D : C, X D) orig = ∑ D : C, Fintype.card (X D) :=
    (@Fintype.card_congr _ _ orig adv (Equiv.refl _)).trans (@Fintype.card_sigma C X _ _)
  rw [he,← hc]
  calc
    _ ≤ ∑ _ : C, M := Finset.sum_le_sum (fun D _ => fib D)
    _ = _ := by simp [Nat.mul_comm]
theorem all_palettes_labelled_count {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] (q δ : ℕ) :
    @Fintype.card (PaletteData G B q δ) (Fintype.ofFinite _) ≤
      ((Fintype.card B).choose q) *
        ((q.choose δ * (q+2-δ)^Fintype.card G)^Fintype.card G *
         (Fintype.card G + Fintype.card B)^((δ+1)*Fintype.card B)) :=
  palette_aggregation q δ _ (fun D => fixed_palette_large_defect_labelled_count q δ (paletteEmbedding D))
theorem all_palettes_trivial_count {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] (q δ : ℕ) :
    @Fintype.card (PaletteData G B q δ) (Fintype.ofFinite _) ≤
      ((Fintype.card B).choose q) *
       ((q+2)^(Fintype.card G * Fintype.card G) *
        (Fintype.card G + Fintype.card B)^((δ+1)*Fintype.card B)) :=
  palette_aggregation q δ _ (fun D => fixed_palette_trivial_labelled_count q δ (paletteEmbedding D))
theorem omitted_three_bound {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] (q δ : ℕ) (h : q+3 ≤ Fintype.card B) (hd : δ ≤ 11) :
    @Fintype.card (PaletteData G B q δ) (Fintype.ofFinite _) ≤
      (Fintype.card B).choose q *
      ((Fintype.card B - 1)^(Fintype.card G * Fintype.card G) *
        (Fintype.card G + Fintype.card B)^(12 * Fintype.card B)) := by
  apply (all_palettes_trivial_count q δ).trans
  apply Nat.mul_le_mul_left _
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left (by omega) _
  · exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
end MO357489.LargeDefect
namespace MO357489.LargeDefect
open scoped BigOperators
theorem omitted_three_total {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] :
    Nat.card (Σ q : Fin (Fintype.card B - 2), Σ δ : Fin 12, PaletteData G B q.val δ.val) ≤
      12 * 2^(Fintype.card B) *
      ((Fintype.card B - 1)^(Fintype.card G * Fintype.card G) *
        (Fintype.card G + Fintype.card B)^(12 * Fintype.card B)) := by
  classical
  let t := Fintype.card B
  let M := (t-1)^(Fintype.card G * Fintype.card G) *
    (Fintype.card G + t)^(12*t)
  rw [@Nat.card_sigma _ _ _ (fun q => by
    letI (δ : Fin 12) : Fintype (PaletteData G B q.val δ.val) := Fintype.ofFinite _
    exact Finite.of_fintype _)]
  have hh (q : Fin (t-2)) : Nat.card (Σ δ : Fin 12, PaletteData G B q.val δ.val) ≤
      12*(t.choose q.val * M) := by
    rw [@Nat.card_sigma _ _ _ (fun _ => by infer_instance)]
    calc
      _ ≤ ∑ _ : Fin 12, t.choose q.val * M := by
        apply Finset.sum_le_sum
        intro δ _
        letI : Fintype (PaletteData G B q.val δ.val) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact omitted_three_bound q.val δ.val (by have := q.isLt; omega) (by have := δ.isLt; omega)
      _ = _ := by simp
  have binom : (∑ q : Fin (t-2), t.choose (q : ℕ)) ≤ 2^t := by
    rw [Fin.sum_univ_eq_sum_range, ← Nat.sum_range_choose]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  calc
    _ ≤ ∑ q : Fin (t-2), 12*(t.choose q.val*M) := Finset.sum_le_sum (fun q _ => hh q)
    _ = 12*(∑ q : Fin (t-2), t.choose q.val)*M := by
      simp_rw [← Nat.mul_assoc]
      rw [← Finset.sum_mul,← Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ binom)
theorem large_defect_total_exact_sum {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] (S : Finset (ℕ × ℕ)) :
    Nat.card (Σ qδ : ↥S, PaletteData G B qδ.val.1 qδ.val.2) ≤
      ∑ qδ : ↥S, ((Fintype.card B).choose qδ.val.1) *
        ((qδ.val.1.choose qδ.val.2 * (qδ.val.1+2-qδ.val.2)^Fintype.card G)^Fintype.card G *
         (Fintype.card G + Fintype.card B)^((qδ.val.2+1)*Fintype.card B)) := by
  classical
  rw [Nat.card_sigma]
  apply Finset.sum_le_sum
  intro qδ _
  letI : Fintype (PaletteData G B qδ.val.1 qδ.val.2) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact all_palettes_labelled_count _ _
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem central_log_total (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a)
    (hlog : 500 ≤ Real.log t) (hupper : a ≤ (11/5)*t*Real.log t) :
    Real.log (a+t) ≤ (11/10)*Real.log t := by
  let L := Real.log t
  have hL : 500 ≤ L := hlog
  have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L/10 by linarith)
  have hlin : 1+(11/5)*L ≤ 1+L/10+(L/10)^2/2 := by nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ L-500 by linarith)]
  have hu : a+t ≤ t * Real.exp (L/10) := by
    have hz := mul_le_mul_of_nonneg_left (hlin.trans hquad) ht.le
    dsimp [L] at hz ⊢
    linarith
  have hp := (Real.log_le_log (by linarith : 0 < a+t) hu)
  rw [Real.log_mul ht.ne' (Real.exp_ne_zero _), Real.log_exp] at hp
  dsimp [L] at hp
  linarith
theorem omitted_three_central_log_bound (a t : ℝ) (ht : 1 < t)
    (hlog : 500 ≤ Real.log t)
    (hlo : (9/5)*t*Real.log t ≤ a) (hhi : a ≤ (11/5)*t*Real.log t) :
    Real.log 12 + t*Real.log 2 + a*a*Real.log (1-1/t) +
      (12*t)*Real.log (a+t) + a*Real.log (a+t) + t*Real.log t ≤
        -(1/2)*a*Real.log t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := by linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hlo
  have hN := central_log_total a t ht0 ha.le hlog hhi
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have h12 : Real.log 12 ≤ 11 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 12 by norm_num)
    norm_num at h
    exact h
  have hm := Real.log_le_sub_one_of_pos (show 0 < 1-1/t by
    rw [sub_pos, div_lt_one ht0]; exact ht)
  have hw := mul_le_mul_of_nonneg_left hm (show 0 ≤ a*a by positivity)
  have hA : (9/5)*a*Real.log t ≤ (a*a)/t := by
    apply (le_div_iff₀ ht0).2
    nlinarith [mul_le_mul_of_nonneg_right hlo ha.le]
  have hC : (12*t)*Real.log (a+t) ≤ (22/3)*a := by
    have hs := mul_le_mul_of_nonneg_left hN (show 0 ≤ 12*t by positivity)
    linarith
  have hF := mul_le_mul_of_nonneg_left hN ha.le
  have hT : t * Real.log t ≤ (5/9)*a := by linarith
  have hsmall : 11+t ≤ a := by
    have hx := mul_le_mul_of_nonneg_left hlog ht0.le
    linarith
  have haL := mul_le_mul_of_nonneg_left hlog ha.le
  have h2t := mul_le_mul_of_nonneg_left h2 ht0.le
  ring_nf at hw hA ⊢
  linarith
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem large_defect_central_log_bound (a t q δ : ℝ) (ht : 400 ≤ t)
    (hq : 0 ≤ q) (hqt : q ≤ t) (hδ : 12 ≤ δ)
    (hlog : 500 ≤ Real.log t)
    (hlo : (9/5)*t*Real.log t ≤ a) (hhi : a ≤ (11/5)*t*Real.log t) :
    a*a*Real.log ((q+2)/t) +
      a*δ*(Real.log t - a/(q+2)) +
      (δ+1)*t*Real.log (a+t) + a*Real.log (a+t) + t*Real.log t ≤
        - (5/2)*a*Real.log t := by
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q+2 := by linarith
  have hL : 0 < Real.log t := by linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hlo
  have hN := central_log_total a t ht0 ha.le hlog hhi
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (q+2)/t by positivity)
  have h2 : (q+2)/t - 1 ≤ 2/t := by
    rw [sub_le_iff_le_add, ← div_self ht0.ne', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hv := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ a*a by positivity)
  have hr : a*a*(2/t) ≤ (22/5)*a*Real.log t := by
    have hh : a/t ≤ (11/5)*Real.log t := by
      apply (div_le_iff₀ ht0).2
      linarith
    have hh := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*a by positivity)
    ring_nf at hh ⊢
    linarith
  have hc : (179/100)*Real.log t ≤ a/(q+2) := by
    apply (le_div_iff₀ hq0).2
    have hh : (179/100)*(q+2) ≤ (9/5)*t := by linarith
    have hh := mul_le_mul_of_nonneg_left hh hL.le
    nlinarith
  have hf : t*Real.log (a+t) ≤ a := by
    have hh := mul_le_mul_of_nonneg_left hN ht0.le
    have hL' : 0 ≤ t*Real.log t := by positivity
    linarith
  have hd : a*δ*(Real.log t - a/(q+2)) ≤ -(79/100)*a*δ*Real.log t := by
    have hh := mul_le_mul_of_nonneg_left (show Real.log t - a/(q+2) ≤ -(79/100)*Real.log t by linarith) (show 0 ≤ a*δ by positivity)
    linarith
  have hd2 : (δ+1)*t*Real.log (a+t) ≤ (δ+1)*a := by
    have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ δ+1 by positivity)
    linarith
  have hd3 : -(79/100)*a*δ*Real.log t + (δ+1)*a ≤ -(7/10)*a*δ*Real.log t + a := by
    have hnon : 0 ≤ a*δ := by positivity
    have hh := mul_le_mul_of_nonneg_left hlog hnon
    ring_nf at hh ⊢
    linarith
  have hf2 := mul_le_mul_of_nonneg_left hN ha.le
  have hf3 : t*Real.log t ≤ a := by
    have hh : 0 ≤ t*Real.log t := by positivity
    linarith
  have hδ12 := mul_le_mul_of_nonneg_right hδ (show 0 ≤ a*Real.log t by positivity)
  have hrest := mul_le_mul_of_nonneg_left hlog ha.le
  linarith
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem omitted_three_central_normalized {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (ht : 1 < Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)* (Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ)) :
    (Nat.card (Σ q : Fin (Fintype.card B - 2), Σ δ : Fin 12, PaletteData G B q.val δ.val) : ℝ) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
        (Fintype.card B : ℝ)^(Fintype.card G * Fintype.card G) ≤
      Real.exp (-(1/2)*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  let a := Fintype.card G
  let t := Fintype.card B
  change 1 < t at ht
  have ht1 : (1:ℝ) < t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hn0 : (0:ℝ) < (a : ℝ)+t := by positivity
  have hz0 : 0 < 1 - 1/(t : ℝ) := by rw [sub_pos,div_lt_one ht0]; exact ht1
  let E := Real.log 12 + (t : ℝ)*Real.log 2 + (a : ℝ)*a*Real.log (1-1/(t : ℝ)) +
    (12*(t : ℝ))*Real.log ((a : ℝ)+t) + (a : ℝ)*Real.log ((a : ℝ)+t) + (t : ℝ)*Real.log t
  have count := omitted_three_total (G := G) (B := B)
  have hcount : (Nat.card (Σ q : Fin (t - 2), Σ δ : Fin 12, PaletteData G B q.val δ.val) : ℝ) ≤
      12 * (2:ℝ)^t * (((t : ℝ) - 1)^(a*a) * ((a : ℝ)+t)^(12*t)) := by
    have h' : (Nat.card (Σ q : Fin (t-2), Σ δ : Fin 12, PaletteData G B q.val δ.val) : ℝ) ≤
      (↑(12 * 2^t * ((t-1)^(a*a) * (a+t)^(12*t))) : ℝ) := by exact_mod_cast count
    push_cast [Nat.cast_sub (show 1 ≤ t by omega)] at h'
    exact h'
  have hA : (a.factorial : ℝ) ≤ ((a:ℝ)+t)^a := by
    have h : (a.factorial : ℝ) ≤ (a:ℝ)^a := by exact_mod_cast Nat.factorial_le_pow a
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith : (a:ℝ) ≤ (a:ℝ)+t) _)
  have hT : (t.factorial : ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul hcount hA (by positivity) (by positivity)) hT (by positivity) (by positivity))
    (inv_nonneg.mpr (show 0 ≤ (t:ℝ)^(a*a) by positivity))
  have hratio : ((t:ℝ)-1)/(t:ℝ) = 1 - 1/(t:ℝ) := by field_simp
  have hrewrite :
      (12 * (2:ℝ)^t * (((t : ℝ) - 1)^(a*a) * ((a : ℝ)+t)^(12*t))) *
      (((a:ℝ)+t)^a) * (t:ℝ)^t * ((t:ℝ)^(a*a))⁻¹ = Real.exp E := by
    dsimp [E]
    rw [show (a : ℝ)*a = ((a*a : ℕ) : ℝ) by push_cast <;> rfl,
      show 12*(t : ℝ) = ((12*t : ℕ) : ℝ) by push_cast <;> rfl]
    simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (12:ℝ)),
      Real.exp_log (by norm_num : 0 < (2:ℝ)), Real.exp_log hz0, Real.exp_log hn0, Real.exp_log ht0]
    rw [← hratio, div_pow, div_eq_mul_inv]
    ring
  change _ * (a.factorial : ℝ) * (t.factorial : ℝ) / (t:ℝ)^(a*a) ≤ _
  rw [div_eq_mul_inv]
  exact (hmul.trans_eq hrewrite).trans (Real.exp_le_exp.mpr
    (omitted_three_central_log_bound a t ht1 hlog hlo hhi))
end MO357489.LargeDefect
namespace MO357489.LargeDefect
theorem large_defect_central_normalized_fixed_palette {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G]
    (q δ : ℕ) (d : Fin q ↪ B) (hδq : δ ≤ q) (hq : q ≤ Fintype.card B) (hd : 12 ≤ δ)
    (ht : 400 ≤ Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)* (Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ)) :
    (Nat.card (Σ f : RankCore G q δ, Completion q d f.val) : ℝ) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
        (Fintype.card B : ℝ)^(Fintype.card G * Fintype.card G) ≤
      Real.exp (-(5/2)*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  let a := Fintype.card G
  let t := Fintype.card B
  have ht0 : (0:ℝ) < t := by change 400 ≤ t at ht; exact_mod_cast (show 0 < t by omega)
  have hn0 : (0:ℝ) < (a : ℝ)+t := by positivity
  have hq0 : (0:ℝ) < (q : ℝ)+2 := by positivity
  have hratio : (0:ℝ) < ((q : ℝ)+2)/t := by positivity
  letI : Fintype (Σ f : RankCore G q δ, Completion q d f.val) := Fintype.ofFinite _
  have cnt := fixed_palette_large_defect_exponential (G := G) q δ hδq d
  have hs : (q.choose δ : ℝ) ≤ (t:ℝ)^δ := by
    exact_mod_cast (Nat.choose_le_pow q δ).trans (Nat.pow_le_pow_left hq _)
  let v := Real.exp (-(a:ℝ)*δ/((q:ℝ)+2))
  let E := (a:ℝ)*a*Real.log (((q:ℝ)+2)/t) +
      (a:ℝ)*δ*(Real.log t - (a:ℝ)/((q:ℝ)+2)) +
      ((δ:ℝ)+1)*t*Real.log ((a:ℝ)+t) + (a:ℝ)*Real.log ((a:ℝ)+t) + (t:ℝ)*Real.log t
  have hcount : (Nat.card (Σ f : RankCore G q δ, Completion q d f.val) : ℝ) ≤
      ((q:ℝ)+2)^(a*a) * ((t:ℝ)^δ*v)^a * ((a:ℝ)+t)^((δ+1)*t) := by
    rw [Nat.card_eq_fintype_card]
    apply cnt.trans
    gcongr
  have hA : (a.factorial : ℝ) ≤ ((a:ℝ)+t)^a := by
    have h : (a.factorial : ℝ) ≤ (a:ℝ)^a := by exact_mod_cast Nat.factorial_le_pow a
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith : (a:ℝ) ≤ (a:ℝ)+t) _)
  have hT : (t.factorial : ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul hcount hA (by positivity) (by positivity)) hT (by positivity) (by positivity))
    (inv_nonneg.mpr (show 0 ≤ (t:ℝ)^(a*a) by positivity))
  have hrewrite :
      (((q:ℝ)+2)^(a*a) * ((t:ℝ)^δ*v)^a * ((a:ℝ)+t)^((δ+1)*t)) *
      (((a:ℝ)+t)^a) * (t:ℝ)^t * ((t:ℝ)^(a*a))⁻¹ = Real.exp E := by
    dsimp [E]
    rw [show (a : ℝ)*a = ((a*a : ℕ) : ℝ) by push_cast <;> rfl,
      show ((δ:ℝ)+1)*(t : ℝ) = (((δ+1)*t : ℕ) : ℝ) by push_cast <;> rfl]
    rw [show (a:ℝ)*δ*(Real.log t - (a:ℝ)/((q:ℝ)+2)) =
      (a:ℝ)*((δ:ℝ)*Real.log t + (-(a:ℝ)*δ/((q:ℝ)+2))) by ring]
    simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log hratio, Real.exp_log hn0, Real.exp_log ht0]
    rw [div_pow, div_eq_mul_inv]
    change _ = _
    dsimp [v]
    ring
  change _ * (a.factorial : ℝ) * (t.factorial : ℝ) / (t:ℝ)^(a*a) ≤ _
  rw [div_eq_mul_inv]
  exact (hmul.trans_eq hrewrite).trans (Real.exp_le_exp.mpr
    (large_defect_central_log_bound a t q δ (by exact_mod_cast ht) (by positivity)
      (by exact_mod_cast hq) (by exact_mod_cast hd) hlog hlo hhi))
end MO357489.LargeDefect
namespace MO357489.LargeDefect
open scoped BigOperators
def largeRankIndices (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (t+1)).product (Finset.range (t+1))).filter (fun qδ => 12 ≤ qδ.2 ∧ qδ.2 ≤ qδ.1)
theorem large_defect_central_normalized_total {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (ht : 400 ≤ Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)* (Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ)) :
    (Nat.card (Σ u : ↥(largeRankIndices (Fintype.card B)), PaletteData G B u.val.1 u.val.2) : ℝ) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
        (Fintype.card B : ℝ)^(Fintype.card G * Fintype.card G) ≤
      Real.exp (-2*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let S := largeRankIndices t
  let K : ℝ := (a.factorial : ℝ) * (t.factorial : ℝ) / (t:ℝ)^(a*a)
  let E : ℝ := Real.exp (-(5/2)*(a:ℝ)*Real.log t)
  let C (u : ↥S) := PaletteData G B u.val.1 u.val.2
  have hb (u : ↥S) : (Nat.card (C u) : ℝ)*K ≤ (2 : ℝ)^t * E := by
    let q := u.val.1
    let δ := u.val.2
    have hu := Finset.mem_filter.mp u.property
    have hp := Finset.mem_product.mp hu.1
    have hq : q ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
    have one (D : PaletteChoice B q) :
        (Nat.card (Σ f : RankCore G q δ, Completion q (paletteEmbedding D) f.val) : ℝ)*K ≤ E := by
      have hh := large_defect_central_normalized_fixed_palette (G := G) q δ (paletteEmbedding D)
        hu.2.2 hq hu.2.1 ht hlog hlo hhi
      convert hh using 1 <;> dsimp [K,E,a,t] <;> ring
    change (Nat.card (Σ D : PaletteChoice B q, Σ f : RankCore G q δ,
      Completion q (paletteEmbedding D) f.val) : ℝ)*K ≤ _
    rw [Nat.card_sigma, Nat.cast_sum, Finset.sum_mul]
    have hD : Fintype.card (PaletteChoice B q) = t.choose q := by
      rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
    calc
      _ ≤ ∑ _ : PaletteChoice B q, E := Finset.sum_le_sum (fun D _ => one D)
      _ = (t.choose q : ℝ)*E := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hD]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow t q) (by dsimp [E]; positivity)
  have hS : Fintype.card (↥S) ≤ (t+1)*(t+1) := by
    rw [Fintype.card_coe]
    calc
      S.card ≤ ((Finset.range (t+1)).product (Finset.range (t+1))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = _ := by simp
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hll : Real.log (2:ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hlt : Real.log ((t:ℝ)+1) ≤ (t:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (t:ℝ)+1 by positivity)
    linarith
  have hlo' : (9/5)*(t:ℝ)*Real.log t ≤ a := hlo
  have hbig : 3*(t:ℝ) ≤ (1/2)*(a:ℝ)*Real.log t := by
    have h1 := mul_le_mul_of_nonneg_left hlog ht0.le
    have ha : 0 ≤ (a:ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hlog ha
    linarith
  have hm : ((t:ℝ)+1)*((t:ℝ)+1)*(2:ℝ)^t*E ≤ Real.exp (-2*(a:ℝ)*Real.log t) := by
    have eq : ((t:ℝ)+1)*((t:ℝ)+1)*(2:ℝ)^t*E =
        Real.exp (Real.log ((t:ℝ)+1)+Real.log ((t:ℝ)+1)+(t:ℝ)*Real.log 2 +
          (-(5/2)*(a:ℝ)*Real.log t)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_nat_mul]
      simp [E,Real.exp_log (show 0 < (t:ℝ)+1 by positivity), Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    rw [eq]
    apply Real.exp_le_exp.mpr
    have ht2 := mul_le_mul_of_nonneg_left hll ht0.le
    linarith
  have htotal : (Nat.card (Σ u : ↥S, C u) : ℝ)*K ≤ Real.exp (-2*(a:ℝ)*Real.log t) := by
    rw [@Nat.card_sigma _ _ _ (fun _ => by dsimp [C]; infer_instance),Nat.cast_sum,Finset.sum_mul]
    calc
      _ ≤ ∑ _ : ↥S, (2:ℝ)^t*E := Finset.sum_le_sum (fun u _ => hb u)
      _ = (Fintype.card (↥S) : ℝ)*((2:ℝ)^t*E) := by simp [nsmul_eq_mul]
      _ ≤ ((t:ℝ)+1)*((t:ℝ)+1)*((2:ℝ)^t*E) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hS) (by dsimp [E]; positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact hm
  convert htotal using 1 <;> dsimp [K,S,a,t,C] <;> ring
end MO357489.LargeDefect
namespace MO357489.Transport
open scoped BigOperators
abbrev Op (G B : Type) := (G ⊕ B) → (G ⊕ B) → (G ⊕ B)
def Gen {G B : Type} (s : G ⊕ B) : Prop := ∃ x : G, s = Sum.inl x
def Valid {G B : Type} (m : Op G B) : Prop :=
  (∀ x y z, m (m x y) z = m x (m y z)) ∧ Generates m Gen ∧
    ∀ x : G, ¬ GeneratesByClosure m (fun s => Gen s ∧ s ≠ Sum.inl x)
theorem core_legal {G B : Type} {m : Op G B} (h : Valid m) (x y : G) :
    m (.inl x) (.inl y) = Sum.inl x ∨
    m (.inl x) (.inl y) = Sum.inl y ∨ ∃ b : B, m (.inl x) (.inl y) = Sum.inr b := by
  have eg : ∀ s, Gen s → ¬ GeneratesByClosure m (fun z => Gen z ∧ z ≠ s) := by
    rintro _ ⟨x,rfl⟩
    exact h.2.2 x
  rcases core_endpoint_or_outside m Gen h.2.1.byClosure eg (.inl x) (.inl y) ⟨x,rfl⟩ ⟨y,rfl⟩ with hx|hy|hb
  · exact Or.inl hx
  · exact Or.inr (Or.inl hy)
  · right; right
    cases hm : m (.inl x) (.inl y) with
    | inl h => exact False.elim (hb ⟨h,hm⟩)
    | inr b => exact ⟨b,rfl⟩
noncomputable def imagePalette {G B : Type} [Fintype G] [Fintype B] (m : Op G B) : Finset B := by
  classical
  exact Finset.univ.filter (fun b => ∃ x y, m (.inl x) (.inl y) = Sum.inr b)
theorem mem_imagePalette {G B : Type} [Fintype G] [Fintype B]
    (m : Op G B) (b : B) :
    b ∈ imagePalette m ↔ ∃ x y, m (.inl x) (.inl y) = Sum.inr b := by
  classical
  simp [imagePalette]
def paletteChoiceOf {B : Type} [Fintype B] [DecidableEq B] (D : Finset B) :
    LargeDefect.PaletteChoice B D.card :=
  ⟨D,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
theorem paletteEmbedding_mem {B : Type} [Fintype B] [DecidableEq B] {q : ℕ}
    (D : LargeDefect.PaletteChoice B q) (c : Fin q) :
    LargeDefect.paletteEmbedding D c ∈ D.val := by
  unfold LargeDefect.paletteEmbedding
  have hD : Fintype.card (↥D.val) = q := (Fintype.card_coe _).trans (Finset.mem_powersetCard.mp D.property).2
  exact ((Fintype.equivFinOfCardEq hD).symm c).property
theorem paletteEmbedding_onto {B : Type} [Fintype B] [DecidableEq B] {q : ℕ}
    (D : LargeDefect.PaletteChoice B q) (b : B) (hb : b ∈ D.val) :
    ∃ c, LargeDefect.paletteEmbedding D c = b := by
  unfold LargeDefect.paletteEmbedding
  have hD : Fintype.card (↥D.val) = q := (Fintype.card_coe _).trans (Finset.mem_powersetCard.mp D.property).2
  let e : (↥D.val) ≃ Fin q := Fintype.equivFinOfCardEq hD
  exact ⟨e ⟨b,hb⟩,congrArg Subtype.val (e.symm_apply_apply ⟨b,hb⟩)⟩
theorem represent_cell {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (m : Op G B) (h : Valid m) (x y : G) :
    ∃ p : LargeDefect.Palette (imagePalette m).card,
      LargeDefect.decode _ (LargeDefect.paletteEmbedding (paletteChoiceOf (imagePalette m))) x y p =
        m (.inl x) (.inl y) := by
  rcases core_legal h x y with hx|hy|⟨b,hb⟩
  · refine ⟨⟨(imagePalette m).card,by omega⟩,?_⟩
    simp [LargeDefect.decode,hx]
  · refine ⟨⟨(imagePalette m).card+1,by omega⟩,?_⟩
    simp [LargeDefect.decode,hy]
  · have hmem := (mem_imagePalette m b).2 ⟨x,y,hb⟩
    obtain ⟨c,hc⟩ := paletteEmbedding_onto (paletteChoiceOf (imagePalette m)) b hmem
    refine ⟨Fin.castAdd 2 c,?_⟩
    have hlt : (Fin.castAdd 2 c).val < (imagePalette m).card := c.isLt
    simp [LargeDefect.decode,hlt,hb]
    exact hc
noncomputable def opCore {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (m : Op G B) (h : Valid m) (x y : G) : LargeDefect.Palette (imagePalette m).card :=
  Classical.choose (represent_cell m h x y)
theorem opCore_decodes {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (m : Op G B) (h : Valid m) (x y : G) :
    LargeDefect.decode _ (LargeDefect.paletteEmbedding (paletteChoiceOf (imagePalette m))) x y (opCore m h x y) =
      m (.inl x) (.inl y) := Classical.choose_spec (represent_cell m h x y)
theorem opCore_covers {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (m : Op G B) (h : Valid m) (c : Fin (imagePalette m).card) :
    ∃ x y, opCore m h x y = Fin.castAdd 2 c := by
  let q := (imagePalette m).card
  let d := LargeDefect.paletteEmbedding (paletteChoiceOf (imagePalette m))
  obtain ⟨x,y,hxy⟩ := (mem_imagePalette m (d c)).1 (paletteEmbedding_mem (paletteChoiceOf (imagePalette m)) c)
  refine ⟨x,y,?_⟩
  have he := (opCore_decodes m h x y).trans hxy
  change LargeDefect.decode q d x y (opCore m h x y) = Sum.inr (d c) at he
  unfold LargeDefect.decode at he
  split at he
  · have hh := congrArg (fun j : Fin q => j.val) (d.injective (Sum.inr.inj he))
    exact Fin.ext hh
  · split at he <;> cases he
end MO357489.Transport
namespace MO357489.Transport
open scoped BigOperators
noncomputable def rowDefect {G : Type} [Fintype G] (q : ℕ) (f : G → G → LargeDefect.Palette q) : ℕ :=
  q - (Finset.univ : Finset G).sup (fun x => (LargeDefect.rowColors q f x).card)
theorem rowDefect_le {G : Type} [Fintype G] (q : ℕ) (f : G → G → LargeDefect.Palette q) :
    rowDefect q f ≤ q := Nat.sub_le _ _
theorem rankExact_from_coverage {G : Type} [Fintype G] [Nonempty G]
    (q : ℕ) (f : G → G → LargeDefect.Palette q) (h : ∀ c : Fin q, ∃ x y, f x y = Fin.castAdd 2 c) :
    LargeDefect.RankExact q (rowDefect q f) f := by
  classical
  let row (x : G) := (LargeDefect.rowColors q f x).card
  let s := (Finset.univ : Finset G).sup row
  have hs : s ≤ q := Finset.sup_le (fun x _ => by simpa using Finset.card_le_univ (LargeDefect.rowColors q f x))
  refine ⟨h,?_ ,?_⟩
  · intro x
    have hx : row x ≤ s := Finset.le_sup (Finset.mem_univ x)
    change q-s+row x ≤ q
    omega
  · obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty row
    refine ⟨x,?_⟩
    change q-s+row x = q
    change s = row x at hx
    omega
noncomputable def opDefect {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (m : Op G B) (h : Valid m) : ℕ :=
  rowDefect (imagePalette m).card (opCore m h)
noncomputable def pack {G B : Type} [Fintype G] [Fintype B] [Nonempty G] [DecidableEq B]
    (m : Op G B) (h : Valid m) :
    LargeDefect.PaletteData G B (imagePalette m).card (opDefect m h) :=
  ⟨paletteChoiceOf (imagePalette m),
    ⟨opCore m h, rankExact_from_coverage _ (opCore m h) (opCore_covers m h)⟩,
    m,h.1,h.2.1,fun x y => (opCore_decodes m h x y).symm⟩
abbrev LargeOps (G B : Type) [Fintype G] [Fintype B] [DecidableEq B] :=
  {m : Op G B // ∃ h : Valid m, 12 ≤ opDefect m h}
abbrev OmittedOps (G B : Type) [Fintype G] [Fintype B] [DecidableEq B] :=
  {m : Op G B // ∃ h : Valid m, opDefect m h ≤ 11 ∧ (imagePalette m).card+3 ≤ Fintype.card B}
noncomputable def largeTransport {G B : Type} [Fintype G] [Fintype B] [Nonempty G] [DecidableEq B] :
    LargeOps G B ↪ (Σ u : ↥(LargeDefect.largeRankIndices (Fintype.card B)), LargeDefect.PaletteData G B u.val.1 u.val.2) where
  toFun m := by
    let h := Classical.choose m.property
    have hh := Classical.choose_spec m.property
    let q := (imagePalette m.val).card
    let δ := opDefect m.val h
    have hq : q ≤ Fintype.card B := Finset.card_le_univ _
    have hd : δ ≤ q := rowDefect_le _ _
    exact ⟨⟨(q,δ), by
      unfold LargeDefect.largeRankIndices
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,hh,hd⟩⟩,
      pack m.val h⟩
  inj' := by
    intro m n he
    exact Subtype.ext (congrArg
      (fun z : Σ u : ↥(LargeDefect.largeRankIndices (Fintype.card B)), LargeDefect.PaletteData G B u.val.1 u.val.2 =>
        z.2.2.2.val) he)
noncomputable def omittedTransport {G B : Type} [Fintype G] [Fintype B] [Nonempty G] [DecidableEq B] :
    OmittedOps G B ↪ (Σ q : Fin (Fintype.card B-2), Σ δ : Fin 12, LargeDefect.PaletteData G B q.val δ.val) where
  toFun m := by
    let h := Classical.choose m.property
    have hh := Classical.choose_spec m.property
    let q := (imagePalette m.val).card
    let δ := opDefect m.val h
    have hq : q+3 ≤ Fintype.card B := hh.2
    have hd : δ ≤ 11 := hh.1
    exact ⟨⟨q,by omega⟩,⟨δ,by omega⟩,pack m.val h⟩
  inj' := by
    intro m n he
    exact Subtype.ext (congrArg
      (fun z : Σ q : Fin (Fintype.card B-2), Σ δ : Fin 12, LargeDefect.PaletteData G B q.val δ.val =>
        z.2.2.2.2.val) he)
end MO357489.Transport
namespace MO357489.PermutationOrbits
variable {X : Type}
abbrev Cyclic (p : Equiv.Perm X) := Subgroup.zpowers p
abbrev Classes (p : Equiv.Perm X) := MulAction.orbitRel.Quotient (Cyclic p) X
def cls (p : Equiv.Perm X) (x : X) : Classes p := Quotient.mk _ x
theorem cls_of_next {p : Equiv.Perm X} (x : X) : cls p (p x) = cls p x := by
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨⟨p,by simpa using Subgroup.zpow_mem_zpowers p 1⟩,rfl⟩
theorem cls_out {p : Equiv.Perm X} (c : Classes p) : cls p c.out = c :=
  Quotient.out_eq c
theorem cls_zpow_witness {p : Equiv.Perm X} {x y : X} (h : cls p x = cls p y) :
    ∃ k : ℤ, (p^k) y = x := by
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
  exact ⟨k, hk ▸ hg⟩
theorem class_card_bound {X : Type} [Finite X] (p : Equiv.Perm X) :
    2*Nat.card (Classes p) ≤ Nat.card X + Nat.card {x : X // p x = x} := by
  classical
  let C := Classes p
  let F := {c : C // p c.out = c.out}
  let M := {c : C // p c.out ≠ c.out}
  let f : C ⊕ M → X := Sum.elim Quotient.out (fun c => p c.val.out)
  have cl (c : C) : cls p c.out = c := cls_out c
  have cm (c : M) : cls p (p c.val.out) = c.val := (cls_of_next c.val.out).trans (cl c.val)
  have hf : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl ((cl x).symm.trans ((congrArg (cls p) h).trans (cl y)))
    · have e : x = y.val := (cl x).symm.trans ((congrArg (cls p) h).trans (cm y))
      subst x
      exact False.elim (y.property h.symm)
    · have e : x.val = y := (cm x).symm.trans ((congrArg (cls p) h).trans (cl y))
      subst y
      exact False.elim (x.property h)
    · exact congrArg Sum.inr (Subtype.ext ((cm x).symm.trans ((congrArg (cls p) h).trans (cm y))))
  have hi := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at hi
  let fixed (c : F) : {x : X // p x = x} := ⟨c.val.out,c.property⟩
  have he : Function.Injective fixed := by
    intro a b h
    exact Subtype.ext ((cl a.val).symm.trans ((congrArg (fun x : {x : X // p x = x} => cls p x.val) h).trans (cl b.val)))
  have hj := Nat.card_le_card_of_injective fixed he
  letI : Fintype C := Fintype.ofFinite _
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype M := Fintype.ofFinite _
  have hc : Nat.card M = Nat.card C - Nat.card F := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl (fun c : C => p c.out = c.out)
  have hF : Nat.card F ≤ Nat.card C := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  change 2*Nat.card C ≤ _
  omega
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
def gridPerm {G : Type} (p : Equiv.Perm G) : Equiv.Perm (G×G) := Equiv.prodCongr p p
noncomputable def moved {G : Type} [Fintype G] (p : Equiv.Perm G) : ℕ :=
  Nat.card {x : G // p x ≠ x}
theorem grid_class_card_bound {G : Type} [Fintype G] (p : Equiv.Perm G) :
    Nat.card (Classes (gridPerm p)) ≤ Fintype.card G*Fintype.card G-
      (Fintype.card G*moved p)/2 := by
  classical
  let a := Fintype.card G
  let r := moved p
  let b := Nat.card {x : G // p x = x}
  have hbr : r = a-b := by
    simp only [r,moved,b,a,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl (fun x : G => p x = x)
  have hb : b ≤ a := by
    dsimp [b,a]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hba : b+r = a := by omega
  let E : {i : G×G // gridPerm p i = i} ≃ ({x : G // p x = x} × {x : G // p x = x}) :=
    ⟨fun i => (⟨i.val.1,congrArg Prod.fst i.property⟩,⟨i.val.2,congrArg Prod.snd i.property⟩),
      fun z => ⟨(z.1.val,z.2.val),Prod.ext z.1.property z.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  have hf := (Nat.card_congr E).trans (Nat.card_prod _ _)
  have hh := class_card_bound (gridPerm p)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := G),hf] at hh
  change 2*Nat.card (Classes (gridPerm p)) ≤ a*a+b*b at hh
  have hx : a*a = b*b+r*b+a*r := by
    calc
      a*a = a*(b+r) := congrArg (fun u => a*u) hba.symm
      _ = _ := by rw [Nat.mul_add,show a*b = b*b+r*b by rw [← Nat.add_mul,hba]]
  change _ ≤ a*a-(a*r)/2
  omega
theorem maps_powers {X Y : Type} (p : Equiv.Perm X) (s : Equiv.Perm Y)
    (f : X → Y) (h : ∀ x, f (p x) = s (f x)) (k : ℤ) (x : X) :
    f ((p^k) x) = (s^k) (f x) := by
  have hn : ∀ n : ℕ, ∀ x, f ((p^n) x) = (s^n) (f x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      simp only [pow_succ, Equiv.Perm.mul_apply, ih, h]
  cases k with
  | ofNat n => exact_mod_cast hn n x
  | negSucc n =>
    simp only [Int.negSucc_eq,zpow_neg,← Int.natCast_succ,zpow_natCast]
    apply (s^(n+1)).injective
    rw [← hn]
    change f ((p^(n+1)) ((p^(n+1)).symm x)) =
      (s^(n+1)) ((s^(n+1)).symm (f x))
    simp
theorem restriction_injective {X Y : Type}
    (p : Equiv.Perm X) (s : Equiv.Perm Y) (f g : X → Y)
    (hf : ∀ x, f (p x) = s (f x)) (hg : ∀ x, g (p x) = s (g x))
    (agree : ∀ c : Classes p, f c.out = g c.out) : f = g := by
  funext x
  let c := cls p x
  obtain ⟨n,he⟩ := cls_zpow_witness (show cls p x = cls p c.out from (cls_out c).symm)
  rw [← he, maps_powers p s f hf, maps_powers p s g hg, agree]
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
open scoped BigOperators
theorem supported_equivariant_count {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : Equiv.Perm X) (s : Equiv.Perm Y)
    (q : ℕ) (hq : 0 < q) (ok : X → Y → Prop)
    (A : Finset X)
    (hcap : ∀ x, Nat.card {y // ok x y} ≤ q + (if x ∈ A then 2 else 0)) :
    (Nat.card {f : X → Y // (∀ x, f (p x) = s (f x)) ∧ ∀ x, ok x (f x)} : ℝ) ≤
      (q:ℝ)^Nat.card (Classes p) * (1+2/(q:ℝ))^A.card := by
  classical
  let C := Classes p
  let K (c : C) := {y // ok c.out y}
  letI : Fintype C := Fintype.ofFinite _
  let J := {f : X → Y // (∀ x, f (p x) = s (f x)) ∧ ∀ x, ok x (f x)}
  let F (f : J) (c : C) : K c := ⟨f.val c.out,f.property.2 c.out⟩
  have hf : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    apply restriction_injective p s f.val g.val f.property.1 g.property.1
    intro c
    exact congrArg (fun v : K c => v.val) (congrFun h c)
  let A' := (Finset.univ : Finset C).filter (fun c => c.out ∈ A)
  have hc : A'.card ≤ A.card := by
    let f (c : ↥A') : ↥A := ⟨c.val.out,(Finset.mem_filter.mp c.property).2⟩
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      exact (cls_out x.val).symm.trans ((congrArg (fun z : ↥A => cls p z.val) h).trans (cls_out y.val))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hv : 0 ≤ (2:ℝ)/q := by positivity
  have hj : (Nat.card J : ℝ) ≤ Nat.card ((c : C) → K c) := by
    exact_mod_cast Nat.card_le_card_of_injective F hf
  rw [Nat.card_pi, Nat.cast_prod] at hj
  refine hj.trans ?_
  calc
    _ ≤ ∏ c : C, (q:ℝ)*(if c.out ∈ A then 1+2/(q:ℝ) else 1) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro c _
      have hh := hcap c.out
      by_cases h : c.out ∈ A
      · rw [if_pos h] at hh ⊢
        have hn : (Nat.card (K c) : ℝ) ≤ (q:ℝ)+2 := by exact_mod_cast hh
        apply hn.trans_eq
        field_simp
      · rw [if_neg h] at hh ⊢
        rw [mul_one]
        exact_mod_cast (Nat.add_zero q ▸ hh)
    _ = (q:ℝ)^Nat.card C * (1+2/(q:ℝ))^A'.card := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card,
        ← Finset.prod_filter,Finset.prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hc) (by positivity)
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
def eligible {G : Type} [DecidableEq G] (W : Finset G) (i : G×G) : Prop :=
  i.1 ∈ W ∨ i.2 ∈ W ∨ i.1 = i.2
noncomputable def allowed {G B : Type} [DecidableEq G] [DecidableEq B]
    (W : Finset G) (D : Finset B) (i : G×G) : Finset (G ⊕ B) := by
  classical
  let base : Finset (G⊕B) := D.map ⟨Sum.inr,Sum.inr_injective⟩
  exact if eligible W i then insert (Sum.inl i.1) (insert (Sum.inl i.2) base) else base
theorem allowed_card {G B : Type} [DecidableEq G] [DecidableEq B]
    (W : Finset G) (D : Finset B) (i : G×G) [Fintype G] [Fintype B]
    (A : Finset (G×G)) (hr : ∀ i, i ∈ A ↔ eligible W i) :
    Nat.card {y // y ∈ allowed W D i} ≤ D.card+(if i ∈ A then 2 else 0) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  by_cases h : i ∈ A
  · rw [if_pos h]
    have h' := (hr i).1 h
    unfold allowed
    rw [if_pos h']
    calc
      _ ≤ (insert (Sum.inl i.2) (D.map ⟨Sum.inr,Sum.inr_injective⟩)).card+1 :=
        Finset.card_insert_le _ _
      _ ≤ _ := by
        have hb := Finset.card_insert_le (Sum.inl i.2) (D.map ⟨Sum.inr,Sum.inr_injective⟩)
        rw [Finset.card_map] at hb
        omega
  · rw [if_neg h]
    have hn : ¬ eligible W i := fun he => h ((hr i).2 he)
    unfold allowed
    rw [if_neg hn,Finset.card_map,Nat.add_zero]
theorem eligible_sites_card {G : Type} [Fintype G] [DecidableEq G] (W : Finset G)
    (A : Finset (G×G)) (hr : ∀ i, i ∈ A ↔ eligible W i) :
    A.card ≤ 2*(Fintype.card G)*W.card + Fintype.card G := by
  classical
  let P := W.product (Finset.univ : Finset G)
  let Q := (Finset.univ : Finset G).product W
  let J := (Finset.univ : Finset G).map ⟨fun z => (z,z),fun a b h => congrArg Prod.fst h⟩
  have hSub : A ⊆ (P∪Q)∪J := by
    rintro ⟨x,y⟩ h
    rcases (hr _).1 h with h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩))
    · change x = y at h
      subst y
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hP : P.card = W.card*Fintype.card G := by simp [P]
  have hQ : Q.card = Fintype.card G*W.card := by simp [Q]
  have hJ : J.card = Fintype.card G := by simp [J]
  have h1 := Finset.card_le_card hSub
  have h2 := Finset.card_union_le (P∪Q) J
  have h3 := Finset.card_union_le P Q
  rw [hP,hQ,Nat.mul_comm W.card] at h3
  rw [hJ] at h2
  rw [Nat.mul_assoc]
  omega
theorem fixed_supported_core_count {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (p : Equiv.Perm G) (s : Equiv.Perm (G⊕B)) (W : Finset G) (D : Finset B)
    (hq : 0 < D.card) :
    (Nat.card {f : G×G → G⊕B // (∀ i, f (gridPerm p i) = s (f i)) ∧ ∀ i, f i ∈ allowed W D i} : ℝ) ≤
      (D.card:ℝ)^(Fintype.card G*Fintype.card G-(Fintype.card G*moved p)/2) *
       (1+2/(D.card:ℝ))^(2*Fintype.card G*W.card+Fintype.card G) := by
  classical
  let A := (Finset.univ : Finset (G×G)).filter (eligible W)
  have ha (i) : i ∈ A ↔ eligible W i := by simp [A]
  have hb := supported_equivariant_count (gridPerm p) s D.card hq
    (fun i y => y ∈ allowed W D i) A (fun i => allowed_card W D i A ha)
  refine hb.trans ?_
  have hc := grid_class_card_bound p
  have hA := eligible_sites_card W A ha
  have hd : (1:ℝ) ≤ D.card := by exact_mod_cast (show 1 ≤ D.card by omega)
  have hbase : (1:ℝ) ≤ 1+2/(D.card:ℝ) := by
    have hh : 0 ≤ (2:ℝ)/(D.card:ℝ) := by positivity
    linarith
  exact mul_le_mul (pow_le_pow_right₀ hd hc) (pow_le_pow_right₀ hbase hA)
    (by positivity) (by positivity)
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
open scoped BigOperators
def Preserves {G B : Type} (m : Transport.Op G B) (p : Equiv.Perm G) (τ : Equiv.Perm B) : Prop :=
  ∀ x y, m ((Equiv.sumCongr p τ) x) ((Equiv.sumCongr p τ) y) = (Equiv.sumCongr p τ) (m x y)
theorem fixed_generators_fix_palette {G B : Type} [Fintype G] [Fintype B]
    (m : Transport.Op G B) (τ : Equiv.Perm B)
    (h : Preserves m (1 : Equiv.Perm G) τ) (b : B) (hb : b ∈ Transport.imagePalette m) :
    τ b = b := by
  obtain ⟨x,y,e⟩ := (Transport.mem_imagePalette m b).1 hb
  have he := h (Sum.inl x) (Sum.inl y)
  change m (.inl x) (.inl y) = (Equiv.sumCongr 1 τ) (m (.inl x) (.inl y)) at he
  rw [e] at he
  exact (Sum.inr.inj he).symm
theorem two_point_perms {C : Type} [Finite C] (h : Nat.card C ≤ 2) :
    Nat.card (Equiv.Perm C) ≤ 2 := by
  classical
  by_cases h2 : Nat.card C = 2
  · obtain ⟨x,y,hxy,hall⟩ := Nat.card_eq_two_iff.mp h2
    let f (p : Equiv.Perm C) := p x
    have hf : Function.Injective f := by
      intro p q he
      ext z
      have hz : z = x ∨ z = y := by
        have : z ∈ ({x,y} : Set C) := by rw [hall]; exact Set.mem_univ _
        simpa using this
      rcases hz with hx|hy
      · rw [hx]; exact he
      rw [hy]
      have hp (r : Equiv.Perm C) : r y ≠ r x := fun e => hxy ((r.injective e).symm)
      obtain ⟨w,hw⟩ := (Nat.card_eq_two_iff' (q x)).mp h2
      exact (hw.2 _ (by simpa [show p x = q x from he] using hp p)).trans (hw.2 _ (hp q)).symm
    exact (Nat.card_le_card_of_injective f hf).trans (by omega)
  · have hs : Subsingleton C := by
      by_cases h0 : Nat.card C = 0
      · letI : Fintype C := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at h0
        have he := Fintype.card_eq_zero_iff.mp h0
        exact ⟨fun x _ => (he.false x).elim⟩
      · exact (Nat.card_eq_one_iff_unique.mp (by omega : Nat.card C = 1)).1
    letI : Subsingleton (Equiv.Perm C) := ⟨fun x y => by ext z; exact hs.elim _ _⟩
    rw [Nat.card_unique]
    decide
theorem permutation_count_fixing_complement {B : Type} [Fintype B] [DecidableEq B]
    (D : Finset B) (hD : Fintype.card B ≤ D.card+2) :
    Nat.card {τ : Equiv.Perm B // ∀ b ∈ D, τ b = b} ≤
     2 := by
  classical
  let C := {b : B // b ∉ D}
  let A := {τ : Equiv.Perm B // ∀ b ∈ D, τ b = b}
  have closed (τ : A) (b : B) (h : τ.val b ∈ D) : b ∈ D := by
    have he := τ.property (τ.val b) h
    exact (τ.val.injective he) ▸ h
  have eqmem (τ : A) (b : B) : τ.val b ∉ D ↔ b ∉ D := by
    constructor
    · intro h hb
      apply h
      rwa [τ.property b hb]
    · exact fun hn hs => hn (closed τ b hs)
  let f (τ : A) : Equiv.Perm C := τ.val.subtypeEquiv (fun b => (eqmem τ b).symm)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    ext b
    by_cases hb : b ∈ D
    · exact (p.property b hb).trans (q.property b hb).symm
    · exact congrArg (fun u : Equiv.Perm C => (u ⟨b,hb⟩).val) h
  have hc : Nat.card C = Fintype.card B-D.card := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_compl (fun b : B => b ∈ D)).trans
      (congrArg (fun n => Fintype.card B-n) (Fintype.card_coe D))
  exact (Nat.card_le_card_of_injective f hf).trans (two_point_perms (by omega : Nat.card C ≤ 2))
theorem invisible_permutations_bound {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (m : Transport.Op G B) (h : Fintype.card B ≤ (Transport.imagePalette m).card+2) :
    Nat.card {τ : Equiv.Perm B // Preserves m (1 : Equiv.Perm G) τ} ≤ 2 := by
  let D := Transport.imagePalette m
  let f (x : {τ : Equiv.Perm B // Preserves m (1 : Equiv.Perm G) τ}) :
      {τ : Equiv.Perm B // ∀ b ∈ D, τ b = b} :=
    ⟨x.val,fun b hb => fixed_generators_fix_palette m x.val x.property b hb⟩
  refine (Nat.card_le_card_of_injective f (fun x y he => Subtype.ext (congrArg (fun z : {τ : Equiv.Perm B // ∀ b ∈ D, τ b = b} => z.val) he))).trans ?_
  exact permutation_count_fixing_complement D h
theorem identity_generator_total {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (P : Transport.Op G B → Prop)
    (hP : ∀ m, P m → Fintype.card B ≤ (Transport.imagePalette m).card+2) :
    Nat.card (Σ τ : Equiv.Perm B, {m : Transport.Op G B // P m ∧ Preserves m (1 : Equiv.Perm G) τ}) ≤
      2*Nat.card {m : Transport.Op G B // P m} := by
  classical
  let C := {m : Transport.Op G B // P m}
  let X (m : C) := {τ : Equiv.Perm B // Preserves m.val (1 : Equiv.Perm G) τ}
  let E : (Σ τ : Equiv.Perm B, {m : Transport.Op G B // P m ∧ Preserves m (1 : Equiv.Perm G) τ}) ≃
      (Σ m : C, X m) :=
    ⟨fun z => ⟨⟨z.2.val,z.2.property.1⟩,z.1,z.2.property.2⟩,
      fun z => ⟨z.2.val,z.1.val,z.1.property,z.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  letI : Fintype C := Fintype.ofFinite _
  rw [Nat.card_congr E,@Nat.card_sigma C X _ (fun _ => by dsimp [X]; infer_instance)]
  calc
    _ ≤ ∑ _ : C, 2 := Finset.sum_le_sum (fun m _ => invisible_permutations_bound m.val (hP _ m.property))
    _ = _ := by change _ = 2*Nat.card C; rw [Nat.card_eq_fintype_card]; simp [Nat.mul_comm]
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
def coreOf {G B : Type} (m : Transport.Op G B) (i : G×G) : G⊕B :=
  m (.inl i.1) (.inl i.2)
def TwelveCover {G B : Type} (f : G×G → G⊕B) : Prop :=
  ∃ R : Finset G, R.card ≤ 12 ∧
    ∀ x y b, f (x,y) = Sum.inr b → ∃ r ∈ R, ∃ z, f (r,z) = Sum.inr b
theorem op_defect_yields_twelve_cover {G B : Type} [Fintype G] [Fintype B] [Nonempty G]
    [DecidableEq G] [DecidableEq B]
    (m : Transport.Op G B) (h : Transport.Valid m) (hd : Transport.opDefect m h ≤ 11) :
    TwelveCover (coreOf m) := by
  let q := (Transport.imagePalette m).card
  let d := LargeDefect.paletteEmbedding (Transport.paletteChoiceOf (Transport.imagePalette m))
  let f := Transport.opCore m h
  have he := Transport.rankExact_from_coverage q f (Transport.opCore_covers m h)
  obtain ⟨R,hR,hcov⟩ := LargeDefect.exact_rank_cover q (Transport.opDefect m h) f he
  refine ⟨R,by omega,?_⟩
  intro x y b hxy
  have hm : b ∈ Transport.imagePalette m := (Transport.mem_imagePalette m b).2 ⟨x,y,hxy⟩
  obtain ⟨c,hc⟩ := Transport.paletteEmbedding_onto (Transport.paletteChoiceOf (Transport.imagePalette m)) b hm
  obtain ⟨r,hr,z,hz⟩ := hcov c
  refine ⟨r,hr,z,?_⟩
  change m (.inl r) (.inl z) = _
  rw [← Transport.opCore_decodes m h r z]
  change LargeDefect.decode q d r z (f r z) = _
  rw [hz]
  have hlt : (Fin.castAdd 2 c).val < q := c.isLt
  simp [LargeDefect.decode,hlt,hc,d]
theorem completion_with_twelve_cover {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (f : G×G → G⊕B) (hf : TwelveCover f) :
    Nat.card {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = f} ≤
      (Fintype.card G+Fintype.card B)^(12*Fintype.card B) := by
  classical
  obtain ⟨R,hR,hcov⟩ := hf
  let S := {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = f}
  let U := ↥R × B → G⊕B
  let F (m : S) (i : ↥R×B) := m.val (.inl i.1.val) (.inr i.2)
  let Rowan : G⊕B → Prop := fun x => ∃ r ∈ R, x = Sum.inl r
  have hSub : ∀ x, Rowan x → Transport.Gen x := by rintro _ ⟨r,_,rfl⟩; exact ⟨r,rfl⟩
  have hFi : Function.Injective F := by
    intro m n hh
    have he (m : S) (x y : G) : m.val (.inl x) (.inl y) = f (x,y) := congrFun m.property.2 (x,y)
    have hCore : ∀ x y, Transport.Gen x → Transport.Gen y → m.val x y = n.val x y := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact (he m x y).trans (he n x y).symm
    have hSide : ∀ x y, Rowan x → ¬ Transport.Gen y → m.val x y = n.val x y := by
      rintro x y ⟨r,hr,rfl⟩ hy
      cases y with
      | inl g => exact False.elim (hy ⟨g,rfl⟩)
      | inr b => exact congrFun hh (⟨r,hr⟩,b)
    have hc : ∀ x y, Transport.Gen x → Transport.Gen y → ¬ Transport.Gen (m.val x y) →
        ∃ u v, Rowan u ∧ Transport.Gen v ∧ m.val u v = m.val x y := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hn
      cases hb : m.val (.inl x) (.inl y) with
      | inl g => exact False.elim (hn ⟨g,hb⟩)
      | inr b =>
        obtain ⟨u,hu,v,hv⟩ := hcov x y b ((he m x y).symm.trans hb)
        exact ⟨.inl u,.inl v,⟨u,hu,rfl⟩,⟨v,rfl⟩,(he m u v).trans hv⟩
    apply Subtype.ext
    funext x y
    exact operations_eq_of_cover m.val n.val m.property.1.1 n.property.1.1 Transport.Gen Rowan
      hSub hCore hSide hc m.property.1.2.1 x y
  have hi := Nat.card_le_card_of_injective F hFi
  have hU : Nat.card U = (Fintype.card G+Fintype.card B)^(R.card*Fintype.card B) := by
    rw [Nat.card_eq_fintype_card]
    dsimp [U]
    rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
  change Nat.card S ≤ Nat.card U at hi
  rw [hU] at hi
  by_cases hpos : 0 < Fintype.card G+Fintype.card B
  · exact hi.trans (Nat.pow_le_pow_right hpos (Nat.mul_le_mul_right _ hR))
  · have h0 : Fintype.card B = 0 := by omega
    simp only [h0,Nat.mul_zero,pow_zero] at hi ⊢
    exact hi
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
open scoped BigOperators
def FixedSupported {G B : Type} [DecidableEq G] [DecidableEq B]
    (p : Equiv.Perm G) (τ : Equiv.Perm B) (W : Finset G) (D : Finset B)
    (m : Transport.Op G B) : Prop :=
  Transport.Valid m ∧ TwelveCover (coreOf m) ∧ Preserves m p τ ∧
    ∀ i, coreOf m i ∈ allowed W D i
theorem actual_fixed_supported_bound {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B]
    (p : Equiv.Perm G) (τ : Equiv.Perm B) (W : Finset G) (D : Finset B)
    (hq : 0 < D.card) :
    (Nat.card {m : Transport.Op G B // FixedSupported p τ W D m} : ℝ) ≤
      (D.card:ℝ)^(Fintype.card G*Fintype.card G-(Fintype.card G*moved p)/2) *
       (1+2/(D.card:ℝ))^(2*Fintype.card G*W.card+Fintype.card G) *
       (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) := by
  classical
  let s := Equiv.sumCongr p τ
  let C := {f : G×G → G⊕B //
    (∀ i, f (gridPerm p i) = s (f i)) ∧ (∀ i, f i ∈ allowed W D i) ∧ TwelveCover f}
  let C' := {f : G×G → G⊕B // (∀ i, f (gridPerm p i) = s (f i)) ∧ ∀ i, f i ∈ allowed W D i}
  let K (f : C) := {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = f.val}
  letI : Fintype C := Fintype.ofFinite _
  let T := {m : Transport.Op G B // FixedSupported p τ W D m}
  let F (m : T) : Σ f : C, K f :=
    ⟨⟨coreOf m.val, (fun i => m.property.2.2.1 (.inl i.1) (.inl i.2)),
       m.property.2.2.2,m.property.2.1⟩,m.val,m.property.1,rfl⟩
  have hF : Function.Injective F := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ f : C, K f => z.2.val) h)
  have hf := Nat.card_le_card_of_injective F hF
  letI (f : C) : Finite (K f) := by dsimp [K]; infer_instance
  rw [@Nat.card_sigma C K _ (fun f => inferInstanceAs (Finite (K f)))] at hf
  have hsum : (∑ f : C, Nat.card (K f)) ≤
      Nat.card C * (Fintype.card G+Fintype.card B)^(12*Fintype.card B) := by
    calc
      _ ≤ ∑ _ : C, (Fintype.card G+Fintype.card B)^(12*Fintype.card B) :=
        Finset.sum_le_sum (fun f _ => completion_with_twelve_cover f.val f.property.2.2)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]; rfl
  let E (f : C) : C' := ⟨f.val,f.property.1,f.property.2.1⟩
  have hinj : Function.Injective E := by
    intro a b h
    exact Subtype.ext (congrArg (fun x : C' => x.val) h)
  have hc : (Nat.card C : ℝ) ≤ Nat.card C' := by exact_mod_cast Nat.card_le_card_of_injective E hinj
  have hb := fixed_supported_core_count p s W D hq
  have htot : (Nat.card T : ℝ) ≤
    (Nat.card C : ℝ)*(Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) := by
    exact_mod_cast hf.trans hsum
  exact htot.trans (mul_le_mul_of_nonneg_right (hc.trans hb) (by positivity))
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
open scoped BigOperators
abbrev Supports {G : Type} [Fintype G] [DecidableEq G] (w : ℕ) :=
  {W : Finset G // W.card ≤ w}
theorem supports_card_le {G : Type} [Fintype G] [DecidableEq G] (w : ℕ) :
    Nat.card (Supports (G := G) w) ≤ (Fintype.card G+1)^w := by
  classical
  let E (W : Finset G) := Fintype.equivFin (↥W)
  let f (W : Supports (G := G) w) (i : Fin w) : Option G :=
    if h : i.val < W.val.card then
      some ((E W.val).symm ⟨i.val, by simpa only [Fintype.card_coe] using h⟩).val
    else none
  have hmem (W : Supports (G := G) w) (g : G) : g ∈ W.val ↔ ∃ i, f W i = some g := by
    constructor
    · intro h
      let j := E W.val ⟨g,h⟩
      have hj : j.val < W.val.card := by simpa only [Fintype.card_coe] using j.isLt
      refine ⟨⟨j.val,hj.trans_le W.property⟩,?_⟩
      dsimp [f]
      rw [if_pos hj]
      exact congrArg (fun x : ↥W.val => some x.val) ((E W.val).symm_apply_apply ⟨g,h⟩)
    · rintro ⟨i,hi⟩
      unfold f at hi
      split at hi
      · exact (Option.some.inj hi) ▸ ((E W.val).symm _).property
      · cases hi
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext g
    rw [hmem,hmem,h]
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_option]
theorem exist_W_D_fixed_support_count {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B]
    (p : Equiv.Perm G) (τ : Equiv.Perm B) (w : ℕ) (ht : 3 ≤ Fintype.card B) :
    (Nat.card {m : Transport.Op G B // ∃ (W : Finset G) (D : Finset B),
      W.card ≤ w ∧ Fintype.card B ≤ D.card+2 ∧ FixedSupported p τ W D m} : ℝ) ≤
      ((Fintype.card G:ℝ)+1)^w*(2:ℝ)^Fintype.card B *
      ((Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G-(Fintype.card G*moved p)/2) *
       (1+2/((Fintype.card B:ℝ)-2))^(2*Fintype.card G*w+Fintype.card G) *
       (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B)) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let U := Supports (G := G) w × {D : Finset B // t ≤ D.card+2}
  let K (u : U) := {m : Transport.Op G B // FixedSupported p τ u.1.val u.2.val m}
  let Z := {m : Transport.Op G B // ∃ (W : Finset G) (D : Finset B),
      W.card ≤ w ∧ t ≤ D.card+2 ∧ FixedSupported p τ W D m}
  let F (z : Z) : Σ u : U, K u :=
    let W := Classical.choose z.property
    let hW := Classical.choose_spec z.property
    let D := Classical.choose hW
    let hd := Classical.choose_spec hW
    ⟨(⟨W,hd.1⟩,⟨D,hd.2.1⟩),z.val,hd.2.2⟩
  have hF : Function.Injective F := by
    intro a b h
    exact Subtype.ext (congrArg (fun v : Σ u : U, K u => v.2.val) h)
  letI : Fintype U := Fintype.ofFinite _
  letI (u : U) : Finite (K u) := by dsimp [K]; infer_instance
  let V := (t:ℝ)^(a*a-(a*moved p)/2)*(1+2/((t:ℝ)-2))^(2*a*w+a)*((a:ℝ)+t)^(12*t)
  have hV : 0 ≤ V := by
    have ht' : (2:ℝ) < t := by exact_mod_cast (show 2 < t by omega)
    dsimp [V]
    positivity
  have hK (u : U) : (Nat.card (K u) : ℝ) ≤ V := by
    let W := u.1.val
    let D := u.2.val
    have hD : t ≤ D.card+2 := u.2.property
    have hD' : D.card ≤ t := Finset.card_le_univ _
    have hW : W.card ≤ w := u.1.property
    have hq : 0 < D.card := by omega
    refine (actual_fixed_supported_bound p τ W D hq).trans ?_
    dsimp [V]
    have ht' : (0:ℝ) < (t:ℝ)-2 := by
      have hh : (2:ℝ) < t := by exact_mod_cast (show 2 < t by omega)
      linarith
    have hx : (t:ℝ)-2 ≤ (D.card:ℝ) := by
      have hh : (t:ℝ) ≤ (D.card:ℝ)+2 := by exact_mod_cast hD
      linarith
    have hq' : (0:ℝ) < D.card := by exact_mod_cast hq
    have hb : 1+2/(D.card:ℝ) ≤ 1+2/((t:ℝ)-2) := by
      have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ht' hx
      linarith
    have hb' : (1:ℝ) ≤ 1+2/((t:ℝ)-2) := by
      have h := div_nonneg (by norm_num : (0:ℝ)≤2) ht'.le
      linarith
    have he : 2*a*W.card+a ≤ 2*a*w+a := Nat.add_le_add_right (Nat.mul_le_mul_left _ hW) _
    have hf : (1+2/(D.card:ℝ))^(2*a*W.card+a) ≤ (1+2/((t:ℝ)-2))^(2*a*w+a) :=
      (pow_le_pow_left₀ (by positivity) hb _).trans (pow_le_pow_right₀ hb' he)
    have hg : (D.card:ℝ)^(a*a-(a*moved p)/2) ≤ (t:ℝ)^(a*a-(a*moved p)/2) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD') _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul hg hf (by positivity) (by positivity)
  have hus : Nat.card U ≤ (a+1)^w*2^t := by
    dsimp [U]
    rw [Nat.card_prod]
    apply Nat.mul_le_mul (supports_card_le w)
    refine (Nat.card_le_card_of_injective (fun D : {D : Finset B // t ≤ D.card+2} => D.val)
      Subtype.val_injective).trans_eq ?_
    rw [Nat.card_eq_fintype_card,Fintype.card_finset]
  have hh : (Nat.card Z : ℝ) ≤ Nat.card (Σ u : U,K u) := by
    exact_mod_cast Nat.card_le_card_of_injective F hF
  rw [@Nat.card_sigma U K _ (fun u => inferInstanceAs (Finite (K u))),Nat.cast_sum] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∑ _ : U, V := Finset.sum_le_sum (fun u _ => hK u)
    _ = (Nat.card U : ℝ)*V := by rw [Nat.card_eq_fintype_card]; simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hus) hV
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
noncomputable def movedFinset {G : Type} [Fintype G] (p : Equiv.Perm G) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => p g ≠ g)
@[simp] theorem mem_movedFinset {G : Type} [Fintype G] (p : Equiv.Perm G) (x : G) :
    x ∈ movedFinset p ↔ p x ≠ x := by
  classical
  simp [movedFinset]
theorem movedFinset_card {G : Type} [Fintype G] (p : Equiv.Perm G) :
    (movedFinset p).card = moved p := by
  classical
  unfold moved
  rw [Nat.card_eq_fintype_card,← Fintype.card_coe (movedFinset p)]
  apply Fintype.card_congr
  exact ⟨fun x => ⟨x.val,(mem_movedFinset p _).1 x.property⟩,
    fun x => ⟨x.val,(mem_movedFinset p _).2 x.property⟩,fun _ => rfl,fun _ => rfl⟩
theorem moved_preserved {G : Type} [Fintype G] (p : Equiv.Perm G) (x : G) :
    p x ∈ movedFinset p ↔ x ∈ movedFinset p := by
  simp only [mem_movedFinset]
  constructor
  · intro h he
    exact h (congrArg p he)
  · exact fun h he => h (p.injective he)
noncomputable def enumerateSet {G : Type} (R : Finset G) {r : ℕ} (h : R.card = r) : Fin r ≃ ↥R :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe R).trans h)).symm
theorem perm_count_moved {G : Type} [Fintype G] (r : ℕ) :
    Nat.card {p : Equiv.Perm G // moved p = r} ≤ (Fintype.card G)^r := by
  classical
  let P := {p : Equiv.Perm G // moved p = r}
  let enum (p : P) := enumerateSet (movedFinset p.val) ((movedFinset_card p.val).trans p.property)
  let f (p : P) (i : Fin r) := p.val ((enum p) i).val
  have hmem (p : P) (x : G) : x ∈ movedFinset p.val ↔ ∃ i, f p i = x := by
    constructor
    · intro hx
      have hh : p.val.symm x ∈ movedFinset p.val := by
        rw [← moved_preserved p.val]
        simpa only [Equiv.apply_symm_apply] using hx
      obtain ⟨i,h⟩ := (enum p).surjective ⟨p.val.symm x,hh⟩
      refine ⟨i,?_⟩
      unfold f
      rw [h]
      exact p.val.apply_symm_apply x
    · rintro ⟨i,rfl⟩
      exact (moved_preserved p.val _).2 ((enum p) i).property
  have hf : Function.Injective f := by
    intro p q he
    have hS : movedFinset p.val = movedFinset q.val := by
      ext x
      rw [hmem,hmem,he]
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ movedFinset p.val
    · let i := (enum p).symm ⟨x,hx⟩
      have hv : ((enum p) i).val = x := congrArg Subtype.val ((enum p).apply_symm_apply ⟨x,hx⟩)
      have hw : ((enum q) i).val = x := by
        have e (S T : Finset G) (h₁ : S.card = r) (h₂ : T.card = r)
            (h : S = T) : ((enumerateSet T h₂) i).val = ((enumerateSet S h₁) i).val := by subst T; rfl
        exact (e _ _ _ _ hS).trans hv
      have hg := congrFun he i
      unfold f at hg
      rwa [hv,hw] at hg
    · have hx' : x ∉ movedFinset q.val := fun hh => hx (hS.symm ▸ hh)
      rw [mem_movedFinset,not_not] at hx hx'
      exact hx.trans hx'.symm
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
theorem nonidentity_moves_two {G : Type} [Fintype G] (p : Equiv.Perm G) (hp : p ≠ 1) :
    2 ≤ moved p := by
  classical
  have h : ∃ x, p x ≠ x := by
    by_contra! he
    apply hp
    ext x
    exact he x
  obtain ⟨x,hx⟩ := h
  have hx' := (mem_movedFinset p x).2 hx
  have hpx := (moved_preserved p x).2 hx'
  have hSub : ({x,p x} : Finset G) ⊆ movedFinset p := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have hh := Finset.card_le_card hSub
  rw [movedFinset_card,Finset.card_insert_of_notMem (by simpa using hx.symm),Finset.card_singleton] at hh
  exact hh
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
open scoped BigOperators
theorem geometric_move_term (a t r : ℕ) (ha : 40 ≤ a) (ht : 1 < t)
    (hr : 2 ≤ r) (hlog : Real.log (a:ℝ) ≤ (11/10)*Real.log (t:ℝ)) :
    (a:ℝ)^r/(t:ℝ)^(a*r/2) ≤ Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ)) := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht1 : (1:ℝ) < t := by exact_mod_cast ht
  have hL : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg ht1.le
  have hfloor : (a:ℝ)*r/2-1 ≤ ((a*r/2:ℕ):ℝ) := by
    have hn : a*r ≤ 2*(a*r/2)+1 := by omega
    have hn' : (a:ℝ)*(r:ℝ) ≤ 2*((a*r/2:ℕ):ℝ)+1 := by exact_mod_cast hn
    linarith
  have h40 : (40:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (11/10:ℝ)*(r:ℝ) - (a:ℝ)*r/2 + 1 ≤ -(1/3)*(a:ℝ) := by
    have hh := mul_nonneg (show 0 ≤ (a:ℝ)-40 by linarith) (show 0 ≤ (r:ℝ)-2 by linarith)
    nlinarith
  have he : (a:ℝ)^r/(t:ℝ)^(a*r/2) =
      Real.exp ((r:ℝ)*Real.log (a:ℝ)-((a*r/2:ℕ):ℝ)*Real.log (t:ℝ)) := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log ha0,Real.exp_log ht0,div_eq_mul_inv]
  rw [he]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (r:ℝ) by positivity)
  have hfo := mul_le_mul_of_nonneg_right hfloor hL
  have hR' := mul_le_mul_of_nonneg_right hR hL
  nlinarith
theorem geometric_move_sum (a t : ℕ) (ha : 40 ≤ a) (ht : 1 < t)
    (hlog : Real.log (a:ℝ) ≤ (11/10)*Real.log (t:ℝ)) :
    (∑ r ∈ Finset.Icc 2 a, (a:ℝ)^r/(t:ℝ)^(a*r/2)) ≤
      ((a:ℝ)+1)*Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ)) := by
  classical
  have hc : (Finset.Icc 2 a).card ≤ a+1 := by
    calc
      _ ≤ (Finset.range (a+1)).card := Finset.card_le_card (by
        intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hx).2))
      _ = _ := Finset.card_range _
  calc
    _ ≤ ∑ _r ∈ Finset.Icc 2 a, Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ)) :=
      Finset.sum_le_sum (fun r hr => geometric_move_term a t r ha ht (Finset.mem_Icc.mp hr).1 hlog)
    _ = ((Finset.Icc 2 a).card:ℝ)*Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem orbit_nonidentity_overhead (a t : ℕ) (ht : 400 ≤ t)
    (hlog : 1000 ≤ Real.log (t:ℝ))
    (hlo : (9/5)*(t:ℝ)*Real.log (t:ℝ) ≤ a)
    (hhi : (a:ℝ) ≤ (11/5)*(t:ℝ)*Real.log (t:ℝ)) :
    ((a:ℝ)+1)^816*(2:ℝ)^t *
      (1+2/((t:ℝ)-2))^(2*a*816+a) *
      ((a:ℝ)+t)^(12*t)*(t:ℝ)^t *
      (((a:ℝ)+1)*Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ))) ≤
        Real.exp (-(1/5)*(a:ℝ)*Real.log (t:ℝ)) := by
  have ht4 : (400:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hL : 0 < Real.log (t:ℝ) := by linarith
  have ha : (0:ℝ) < a := lt_of_lt_of_le (by positivity) hlo
  have hn := MO357489.LargeDefect.central_log_total a t ht0 ha.le (by linarith) hhi
  have hn1 : Real.log ((a:ℝ)+1) ≤ (11/10)*Real.log (t:ℝ) :=
    (Real.log_le_log (by positivity) (by linarith : (a:ℝ)+1 ≤ (a:ℝ)+t)).trans hn
  have h2 : Real.log (2:ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hd : (0:ℝ) < (t:ℝ)-2 := by linarith
  have hv : Real.log (1+2/((t:ℝ)-2)) ≤ (1/190:ℝ) := by
    have hp : 0 < (1:ℝ)+2/((t:ℝ)-2) := by positivity
    have hh := Real.log_le_sub_one_of_pos hp
    have hi : (2:ℝ)/((t:ℝ)-2) ≤ 1/190 := (div_le_iff₀ hd).2 (by linarith)
    linarith
  have hd' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1633*(a:ℝ) by positivity)
  have hn12 : 12*(t:ℝ)*Real.log ((a:ℝ)+t) ≤ (22/3)*(a:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 12*(t:ℝ) by positivity)
    linarith
  have hT : (t:ℝ)*Real.log (t:ℝ) ≤ (5/9)*(a:ℝ) := by linarith
  have ht2 := mul_le_mul_of_nonneg_left h2 ht0.le
  have hT' : (t:ℝ) ≤ (a:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlog ht0.le
    linarith
  have haL := mul_le_mul_of_nonneg_left hlog ha.le
  have hBig : (50000:ℝ) ≤ a := by
    have hm := mul_le_mul_of_nonneg_left hlog ht0.le
    linarith
  have hBigL := mul_le_mul_of_nonneg_right hBig hL.le
  let E := 816*Real.log ((a:ℝ)+1)+(t:ℝ)*Real.log (2:ℝ) +
    1633*(a:ℝ)*Real.log (1+2/((t:ℝ)-2)) +
    12*(t:ℝ)*Real.log ((a:ℝ)+t)+(t:ℝ)*Real.log (t:ℝ)+
    Real.log ((a:ℝ)+1) - (1/3)*(a:ℝ)*Real.log (t:ℝ)
  have hE : E ≤ -(1/5)*(a:ℝ)*Real.log (t:ℝ) := by dsimp [E]; linarith
  have hpA : 0 < (a:ℝ)+1 := by positivity
  have hpD : 0 < (1:ℝ)+2/((t:ℝ)-2) := by
    have hh := div_pos (by norm_num : (0:ℝ)<2) hd
    linarith
  have hpN : 0 < (a:ℝ)+t := by positivity
  have hp1 := pow_pos hpA 816
  have hp2 := pow_pos (by norm_num : (0:ℝ)<2) t
  have hp3 := pow_pos hpD (2*a*816+a)
  have hp4 := pow_pos hpN (12*t)
  have hp5 := pow_pos ht0 t
  have hp6 := Real.exp_pos (-(1/3)*(a:ℝ)*Real.log (t:ℝ))
  apply (Real.log_le_log_iff (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4) hp5)
    (mul_pos hpA hp6)) (Real.exp_pos _)).mp
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4) hp5).ne' (mul_pos hpA hp6).ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4).ne' hp5.ne',
    Real.log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
    Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_mul hpA.ne' hp6.ne', Real.log_exp,Real.log_exp]
  simp only [Real.log_pow]
  push_cast
  dsimp [E] at hE
  nlinarith only [hE]
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
open scoped BigOperators
def SupportedChoice {G B : Type} [DecidableEq G] [DecidableEq B] [Fintype B]
    (p : Equiv.Perm G) (τ : Equiv.Perm B) (w : ℕ) (m : Transport.Op G B) : Prop :=
  ∃ (W : Finset G) (D : Finset B), W.card ≤ w ∧ Fintype.card B ≤ D.card+2 ∧ FixedSupported p τ W D m
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem nonidentity_supported_sum {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)]
    (ht : 400 ≤ Fintype.card B)
    (hlog : 1000 ≤ Real.log (Fintype.card B:ℝ))
    (hlo : (9/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G:ℝ) ≤ (11/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ)) :
    (∑ p ∈ Finset.univ.erase (1 : Equiv.Perm G), ∑ τ : Equiv.Perm B,
      (Nat.card {m : Transport.Op G B // SupportedChoice p τ 816 m} : ℝ) /
        (Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G)) ≤
      Real.exp (-(1/5)*(Fintype.card G:ℝ)*Real.log (Fintype.card B:ℝ)) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let Ov : ℝ := ((a:ℝ)+1)^816*(2:ℝ)^t*(1+2/((t:ℝ)-2))^(2*a*816+a)*((a:ℝ)+t)^(12*t)
  let w (r : ℕ) : ℝ := (t:ℝ)^t*Ov/(t:ℝ)^(a*r/2)
  let S := Finset.univ.erase (1 : Equiv.Perm G)
  let R := Finset.Icc 2 a
  let V (p : Equiv.Perm G) := ∑ τ : Equiv.Perm B,
    (Nat.card {m : Transport.Op G B // SupportedChoice p τ 816 m} : ℝ) / (t:ℝ)^(a*a)
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have htt : (2:ℝ) < t := by exact_mod_cast (show 2 < t by omega)
  have hv : 0 ≤ Ov := by
    have hp : 0 < (t:ℝ)-2 := by linarith
    dsimp [Ov]; positivity
  have hw (r) : 0 ≤ w r := by dsimp [w]; positivity
  have hr (p : Equiv.Perm G) : moved p ≤ a := by
    rw [← movedFinset_card]
    exact Finset.card_le_univ _
  have hNS (p : Equiv.Perm G) (hp : p ∈ S) : moved p ∈ R :=
    Finset.mem_Icc.mpr ⟨nonidentity_moves_two p (Finset.mem_erase.mp hp).1,hr p⟩
  have hτ : (Fintype.card (Equiv.Perm B):ℝ) ≤ (t:ℝ)^t := by
    have hn := Fintype.card_le_of_injective (fun p : Equiv.Perm B => (p : B → B)) (fun p q h => Equiv.ext (congrFun h))
    rw [Fintype.card_fun] at hn
    exact_mod_cast hn
  have hnorm (p : Equiv.Perm G) (τ : Equiv.Perm B) :
      (Nat.card {m : Transport.Op G B // SupportedChoice p τ 816 m} : ℝ) / (t:ℝ)^(a*a) ≤
        Ov/(t:ℝ)^(a*moved p/2) := by
    let z : ℝ := (t:ℝ)^(a*a-a*moved p/2)
    let b : ℝ := (t:ℝ)^(a*moved p/2)
    have H := exist_W_D_fixed_support_count p τ 816 (by omega)
    have rearr (A B C D E : ℝ) : A*B*(C*D*E) = (A*B*D*E)*C := by ac_rfl
    have H' : (Nat.card {m : Transport.Op G B // SupportedChoice p τ 816 m} : ℝ) ≤ Ov*z := by
      exact H.trans_eq (rearr _ _ _ _ _)
    have hh : a*moved p/2 ≤ a*a := by
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (hr p))
    have eq : (t:ℝ)^(a*a) = b*z := by
      change (t:ℝ)^(a*a) = (t:ℝ)^(a*moved p/2)*(t:ℝ)^(a*a-a*moved p/2)
      rw [← pow_add,Nat.add_sub_of_le hh]
    have hz0 : z ≠ 0 := (pow_pos ht0 _).ne'
    rw [eq]
    exact (div_le_div_of_nonneg_right H' (show 0 ≤ b*z by
      exact mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg ht0.le _))).trans_eq
      (mul_div_mul_right Ov b hz0)
  have hV (p : Equiv.Perm G) : V p ≤ w (moved p) := by
    calc
      _ ≤ ∑ _ : Equiv.Perm B, Ov/(t:ℝ)^(a*moved p/2) :=
        Finset.sum_le_sum (fun τ _ => hnorm p τ)
      _ = (Fintype.card (Equiv.Perm B):ℝ)*(Ov/(t:ℝ)^(a*moved p/2)) := by simp [nsmul_eq_mul]
      _ ≤ (t:ℝ)^t*(Ov/(t:ℝ)^(a*moved p/2)) := mul_le_mul_of_nonneg_right hτ (by positivity)
      _ = _ := by
        change (t:ℝ)^t*(Ov/(t:ℝ)^(a*moved p/2)) = ((t:ℝ)^t*Ov)/(t:ℝ)^(a*moved p/2)
        exact (mul_div_assoc _ _ _).symm
  have hgroup (r : ℕ) : ((S.filter (fun p => moved p = r)).card:ℝ) ≤ (a:ℝ)^r := by
    let f (p : ↥(S.filter (fun p => moved p = r))) : {p : Equiv.Perm G // moved p = r} :=
      ⟨p.val,(Finset.mem_filter.mp p.property).2⟩
    have hf : Function.Injective f := by
      intro p q h; exact Subtype.ext (congrArg (fun x : {p : Equiv.Perm G // moved p = r} => x.val) h)
    have h := (Nat.card_le_card_of_injective f hf).trans (perm_count_moved (G := G) r)
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
    exact_mod_cast h
  have hsum : ∑ p ∈ S, V p ≤ ∑ r ∈ R, (a:ℝ)^r*w r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := R) (g := moved) hNS]
    apply Finset.sum_le_sum
    intro r hr
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => moved p = r), w r := by
        apply Finset.sum_le_sum
        intro p hp
        simpa only [(Finset.mem_filter.mp hp).2] using hV p
      _ = ((S.filter (fun p => moved p = r)).card:ℝ)*w r := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hgroup r) (hw r)
  have hlogA : Real.log (a:ℝ) ≤ (11/10)*Real.log (t:ℝ) := by
    have hL : 0 < Real.log (t:ℝ) := by linarith
    have ha : (0:ℝ) < a := lt_of_lt_of_le (by positivity) hlo
    exact (Real.log_le_log ha (by linarith : (a:ℝ) ≤ (a:ℝ)+t)).trans
      (LargeDefect.central_log_total a t ht0 ha.le (by linarith) hhi)
  have h40 : 40 ≤ a := by
    have hT : (400:ℝ) ≤ t := by exact_mod_cast ht
    have he := mul_le_mul_of_nonneg_left hlog ht0.le
    exact_mod_cast (show (40:ℝ) ≤ a by linarith)
  have heq : (∑ r ∈ R,(a:ℝ)^r*w r) =
      ((t:ℝ)^t*Ov) * ∑ r ∈ R,(a:ℝ)^r/(t:ℝ)^(a*r/2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [w]
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  change ∑ p ∈ S, V p ≤ _
  rw [heq] at hsum
  apply hsum.trans
  refine (mul_le_mul_of_nonneg_left (geometric_move_sum a t h40 (by omega) hlogA) (by positivity)).trans ?_
  have hh := orbit_nonidentity_overhead a t ht hlog hlo hhi
  dsimp [Ov]
  refine le_trans (le_of_eq ?_) hh
  ac_rfl
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
abbrev Relabels (G B : Type) := Equiv.Perm G × Equiv.Perm B
def relabel {G B : Type} (u : Relabels G B) : Equiv.Perm (G⊕B) :=
  Equiv.sumCongr u.1 u.2
def act {G B : Type} (u : Relabels G B) (m : Transport.Op G B) : Transport.Op G B :=
  fun x y => relabel u (m ((relabel u).symm x) ((relabel u).symm y))
theorem act_fixed_iff {G B : Type} (u : Relabels G B) (m : Transport.Op G B) :
    act u m = m ↔ Preserves m u.1 u.2 := by
  constructor
  · intro h x y
    have he := congrFun (congrFun h (relabel u x)) (relabel u y)
    simpa only [act,relabel,Equiv.symm_apply_apply] using he.symm
  · intro h
    funext x y
    have he := h ((relabel u).symm x) ((relabel u).symm y)
    simpa only [act,relabel,Equiv.apply_symm_apply] using he.symm
def restrictedAction {G B : Type} (P : Transport.Op G B → Prop)
    (invariant : ∀ u m, P m → P (act u m)) :
    MulAction (Relabels G B) {m : Transport.Op G B // P m} where
  smul u m := ⟨act u m.val,invariant u m.val m.property⟩
  one_smul m := by
    apply Subtype.ext
    funext x y
    have he : relabel (1 : Relabels G B) = 1 := by ext x; cases x <;> rfl
    change (act 1 m.val) x y = m.val x y
    rw [act,he]
    rfl
  mul_smul u v m := by
    apply Subtype.ext
    funext x y
    have he : relabel (u*v) = relabel u * relabel v := by ext x; cases x <;> rfl
    change (act (u*v) m.val) x y = (act u (act v m.val)) x y
    rw [act,he]
    rfl
theorem orbit_classes_fixed_count {G B : Type} [Fintype G] [Fintype B]
    (P : Transport.Op G B → Prop) (invariant : ∀ u m, P m → P (act u m))
    [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)] :
    letI := restrictedAction P invariant
    Nat.card (MulAction.orbitRel.Quotient (Relabels G B) {m : Transport.Op G B // P m}) *
      (Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B)) =
      ∑ p : Equiv.Perm G, ∑ τ : Equiv.Perm B, Nat.card {m : Transport.Op G B // P m ∧ Preserves m p τ} := by
  classical
  letI := restrictedAction P invariant
  let C := {m : Transport.Op G B // P m}
  letI : Fintype C := Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient (Relabels G B) C) := Fintype.ofFinite _
  letI (u : Relabels G B) : Fintype (MulAction.fixedBy C u) := Fintype.ofFinite _
  have he (p : Equiv.Perm G) (τ : Equiv.Perm B) :
      Nat.card {m : Transport.Op G B // P m ∧ Preserves m p τ} =
      Fintype.card (MulAction.fixedBy C (p,τ)) := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    let eqv (m : C) : m ∈ MulAction.fixedBy C (p,τ) ↔ Preserves m.val p τ := by
      change (p,τ) • m = m ↔ _
      constructor
      · intro h
        exact (act_fixed_iff (p,τ) m.val).mp (congrArg Subtype.val h)
      · intro h
        exact Subtype.ext ((act_fixed_iff (p,τ) m.val).mpr h)
    exact ⟨fun m => ⟨⟨m.val,m.property.1⟩,(eqv _).mpr m.property.2⟩,
      fun m => ⟨m.val.val,m.val.property,(eqv _).mp m.property⟩,fun _ => rfl,fun _ => rfl⟩
  simp_rw [he]
  rw [Nat.card_eq_fintype_card]
  have hb := (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Relabels G B) C).symm
  rw [Fintype.card_prod,Fintype.sum_prod_type] at hb
  exact hb
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
theorem act_eq_iff_part_isomorphism {G B : Type} (u : Relabels G B)
    (m n : Transport.Op G B) :
    act u m = n ↔ ∀ x y, n (relabel u x) (relabel u y) = relabel u (m x y) := by
  constructor
  · intro h x y
    have he := congrFun (congrFun h (relabel u x)) (relabel u y)
    simpa only [act,Equiv.symm_apply_apply] using he.symm
  · intro h
    funext x y
    have he := h ((relabel u).symm x) ((relabel u).symm y)
    simpa only [act,Equiv.apply_symm_apply] using he.symm
theorem orbit_is_exact_part_isomorphism {G B : Type}
    (P : Transport.Op G B → Prop) (invariant : ∀ u m, P m → P (act u m))
    (m n : {m : Transport.Op G B // P m}) :
    letI := restrictedAction P invariant
    MulAction.orbitRel (Relabels G B) {m : Transport.Op G B // P m} n m ↔
      ∃ u : Relabels G B, ∀ x y, n.val (relabel u x) (relabel u y) = relabel u (m.val x y) := by
  letI := restrictedAction P invariant
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,(act_eq_iff_part_isomorphism u m.val n.val).mp (congrArg Subtype.val h)⟩
  · rintro ⟨u,h⟩
    exact ⟨u,Subtype.ext ((act_eq_iff_part_isomorphism u m.val n.val).mpr h)⟩
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
theorem act_mul_at {G B : Type} (u : Relabels G B) (m : Transport.Op G B) (x y : G⊕B) :
    act u m (relabel u x) (relabel u y) = relabel u (m x y) := by
  simp [act]
theorem relabel_gen_iff {G B : Type} (u : Relabels G B) (x : G⊕B) :
    Transport.Gen (relabel u x) ↔ Transport.Gen x := by
  cases x <;> simp [relabel,Transport.Gen,Equiv.sumCongr]
theorem act_valid {G B : Type} (u : Relabels G B) (m : Transport.Op G B)
    (hm : Transport.Valid m) : Transport.Valid (act u m) := by
  let e := relabel u
  let n := act u m
  have mul (x y) : n (e x) (e y) = e (m x y) := act_mul_at u m x y
  have hassoc : ∀ x y z, n (n x y) z = n x (n y z) := by
    intro x y z
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := e.surjective z
    simp only [mul,hm.1]
  refine ⟨hassoc, GeneratesByClosure.byWords hassoc ?_,?_⟩
  · intro P hp hbase x
    obtain ⟨x,rfl⟩ := e.surjective x
    apply hm.2.1.byClosure (fun z => P (e z)) _ _ x
    · intro x y hx hy
      rw [← mul]
      exact hp (e x) (e y) hx hy
    · intro y hy
      exact hbase (e y) ((relabel_gen_iff u y).2 hy)
  · intro g hn
    apply hm.2.2 (u.1.symm g)
    intro P hp hb x
    let Q (z : G⊕B) := P (e.symm z)
    have hq : ClosedFor n Q := by
      intro y z hy hz
      obtain ⟨y,rfl⟩ := e.surjective y
      obtain ⟨z,rfl⟩ := e.surjective z
      simpa only [Q,mul,Equiv.symm_apply_apply] using hp y z
        (by simpa only [Q,Equiv.symm_apply_apply] using hy)
        (by simpa only [Q,Equiv.symm_apply_apply] using hz)
    have hbase : ∀ z, Transport.Gen z ∧ z ≠ Sum.inl g → Q z := by
      rintro _ ⟨⟨y,rfl⟩,hy⟩
      change P (Sum.inl (u.1.symm y))
      refine hb _ ⟨⟨_,rfl⟩,?_⟩
      intro eq
      exact hy (congrArg Sum.inl (u.1.symm.injective (Sum.inl.inj eq)))
    simpa only [Q,Equiv.symm_apply_apply] using hn Q hq hbase (e x)
theorem palette_relabel {G B : Type} [Fintype G] [Fintype B] (u : Relabels G B)
    (m : Transport.Op G B) :
    Transport.imagePalette (act u m) = (Transport.imagePalette m).map u.2.toEmbedding := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨x,y,h⟩ := (Transport.mem_imagePalette (act u m) b).1 hb
    obtain ⟨x,rfl⟩ := u.1.surjective x
    obtain ⟨y,rfl⟩ := u.1.surjective y
    have he := act_mul_at u m (.inl x) (.inl y)
    change act u m (.inl (u.1 x)) (.inl (u.1 y)) = _ at he
    rw [h] at he
    have hc : m (.inl x) (.inl y) = Sum.inr (u.2.symm b) := by
      apply (relabel u).injective
      change relabel u _ = Sum.inr (u.2 (u.2.symm b))
      rw [he.symm,Equiv.apply_symm_apply]
    exact Finset.mem_map.mpr ⟨u.2.symm b,(Transport.mem_imagePalette m _).2 ⟨x,y,hc⟩,u.2.apply_symm_apply b⟩
  · intro hb
    obtain ⟨c,hc,heq⟩ := Finset.mem_map.mp hb
    obtain ⟨x,y,h⟩ := (Transport.mem_imagePalette m c).1 hc
    refine (Transport.mem_imagePalette (act u m) _).2 ⟨u.1 x,u.1 y,?_⟩
    have he := act_mul_at u m (.inl x) (.inl y)
    rw [h] at he
    exact he.trans (congrArg Sum.inr heq)
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
theorem allowed_iff {G B : Type} [DecidableEq G] [DecidableEq B]
    (W : Finset G) (D : Finset B) (i : G×G) (z : G⊕B) :
    z ∈ allowed W D i ↔
      (∃ b ∈ D, z = Sum.inr b) ∨
        (eligible W i ∧ (z = Sum.inl i.1 ∨ z = Sum.inl i.2)) := by
  classical
  have hb : z ∈ D.map (⟨Sum.inr,Sum.inr_injective⟩ : B ↪ G⊕B) ↔
      ∃ b ∈ D, z = Sum.inr b := by
    constructor
    · intro h; obtain ⟨b,hb,hz⟩ := Finset.mem_map.mp h
      exact ⟨b,hb,hz.symm⟩
    · rintro ⟨b,hb,rfl⟩
      exact Finset.mem_map.mpr ⟨b,hb,rfl⟩
  by_cases h : eligible W i
  · unfold allowed
    rw [if_pos h,Finset.mem_insert,Finset.mem_insert,hb]
    simp [h,or_assoc,or_left_comm,or_comm]
  · unfold allowed
    rw [if_neg h,hb]
    simp [h]
theorem allowed_mapped {G B : Type} [DecidableEq G] [DecidableEq B]
    (u : Relabels G B) (W : Finset G) (D : Finset B) (x y : G) (z : G⊕B)
    (h : z ∈ allowed W D (x,y)) :
    relabel u z ∈ allowed (W.map u.1.toEmbedding) (D.map u.2.toEmbedding) (u.1 x,u.1 y) := by
  rw [allowed_iff] at h ⊢
  rcases h with ⟨b,hb,rfl⟩|⟨he,he'⟩
  · exact Or.inl ⟨u.2 b,Finset.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩
  · right
    refine ⟨?_ ,?_⟩
    · rcases he with hx|hy|hxy
      · exact Or.inl (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
      · exact Or.inr (Or.inl (Finset.mem_map.mpr ⟨y,hy,rfl⟩))
      · exact Or.inr (Or.inr (congrArg u.1 hxy))
    · rcases he' with hx|hy
      · exact Or.inl (congrArg (relabel u) hx)
      · exact Or.inr (congrArg (relabel u) hy)
theorem act_twelve_cover {G B : Type} (u : Relabels G B) (m : Transport.Op G B)
    (hf : TwelveCover (coreOf m)) : TwelveCover (coreOf (act u m)) := by
  obtain ⟨R,hR,hcov⟩ := hf
  refine ⟨R.map u.1.toEmbedding,by simpa using hR,?_⟩
  intro x y b h
  obtain ⟨x,rfl⟩ := u.1.surjective x
  obtain ⟨y,rfl⟩ := u.1.surjective y
  obtain ⟨b,rfl⟩ := u.2.surjective b
  have hm : coreOf m (x,y) = Sum.inr b := by
    apply (relabel u).injective
    exact (act_mul_at u m (.inl x) (.inl y)).symm.trans h
  obtain ⟨r,hr,z,hz⟩ := hcov x y b hm
  exact ⟨u.1 r,Finset.mem_map.mpr ⟨r,hr,rfl⟩,u.1 z,
    (act_mul_at u m (.inl r) (.inl z)).trans (congrArg (relabel u) hz)⟩
def TripleConstant {G B : Type} (m : Transport.Op G B) : Prop :=
  ∃ e, ∀ x y z, m (m x y) z = e
theorem act_not_triple_constant {G B : Type} (u : Relabels G B) (m : Transport.Op G B)
    (h : ¬ TripleConstant m) : ¬ TripleConstant (act u m) := by
  rintro ⟨e,he⟩
  obtain ⟨e,rfl⟩ := (relabel u).surjective e
  apply h
  refine ⟨e,?_⟩
  intro x y z
  have hh := he (relabel u x) (relabel u y) (relabel u z)
  rw [act_mul_at,act_mul_at] at hh
  exact (relabel u).injective hh
def Remainder {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (m : Transport.Op G B) : Prop :=
  Transport.Valid m ∧ ¬ TripleConstant m ∧ TwelveCover (coreOf m) ∧
    Fintype.card B ≤ (Transport.imagePalette m).card+2 ∧
    ∃ W : Finset G, W.card ≤ 816 ∧ ∀ i, coreOf m i ∈ allowed W (Transport.imagePalette m) i
theorem remainder_invariant {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (u : Relabels G B) (m : Transport.Op G B) (h : Remainder m) : Remainder (act u m) := by
  obtain ⟨hv,hn,hc,hD,W,hW,hu⟩ := h
  refine ⟨act_valid u m hv,act_not_triple_constant u m hn,act_twelve_cover u m hc,?_ ,
    W.map u.1.toEmbedding,by simpa using hW,?_⟩
  · rw [palette_relabel,Finset.card_map]
    exact hD
  · rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := u.1.surjective x
    obtain ⟨y,rfl⟩ := u.1.surjective y
    rw [palette_relabel]
    have he : coreOf (act u m) (u.1 x,u.1 y) = relabel u (coreOf m (x,y)) :=
      act_mul_at u m (.inl x) (.inl y)
    rw [he]
    exact allowed_mapped u W (Transport.imagePalette m) x y _ (hu (x,y))
end MO357489.PermutationOrbits
namespace MO357489.PermutationOrbits
open scoped BigOperators
theorem remainder_orbits_bound {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)]
    (ht : 400 ≤ Fintype.card B)
    (hlog : 1000 ≤ Real.log (Fintype.card B:ℝ))
    (hlo : (9/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G:ℝ) ≤ (11/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ)) :
    let P := Remainder (G := G) (B := B)
    letI := restrictedAction P (remainder_invariant (G := G) (B := B))
    (Nat.card (MulAction.orbitRel.Quotient (Relabels G B) {m : Transport.Op G B // P m}) : ℝ) *
      (Fintype.card (Equiv.Perm G):ℝ)*(Fintype.card (Equiv.Perm B):ℝ) /
      (Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G) ≤
      (2:ℝ)*Nat.card {m : Transport.Op G B // P m} /
        (Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G) +
      Real.exp (-(1/5)*(Fintype.card G:ℝ)*Real.log (Fintype.card B:ℝ)) := by
  classical
  let P := Remainder (G := G) (B := B)
  letI := restrictedAction P (remainder_invariant (G := G) (B := B))
  let X := {m : Transport.Op G B // P m}
  let A := MulAction.orbitRel.Quotient (Relabels G B) X
  let t := Fintype.card B
  let a := Fintype.card G
  let Bn := (t:ℝ)^(a*a)
  let C (p : Equiv.Perm G) (τ : Equiv.Perm B) := {m : Transport.Op G B // P m ∧ Preserves m p τ}
  let C' (p : Equiv.Perm G) (τ : Equiv.Perm B) := {m : Transport.Op G B // SupportedChoice p τ 816 m}
  let S := (Finset.univ : Finset (Equiv.Perm G)).erase 1
  have hb := orbit_classes_fixed_count P (remainder_invariant (G := G) (B := B))
  have heq : (Nat.card A : ℝ)*(Fintype.card (Equiv.Perm G):ℝ)*(Fintype.card (Equiv.Perm B):ℝ) =
      ∑ p : Equiv.Perm G, ∑ τ : Equiv.Perm B, (Nat.card (C p τ):ℝ) := by
    rw [mul_assoc]
    exact_mod_cast hb
  have hE : (∑ p ∈ S, ∑ τ : Equiv.Perm B, (Nat.card (C p τ):ℝ)/Bn) ≤
      Real.exp (-(1/5)*(a:ℝ)*Real.log t) := by
    refine le_trans ?_ (nonidentity_supported_sum (G := G) (B := B) ht hlog hlo hhi)
    apply Finset.sum_le_sum
    intro p _
    apply Finset.sum_le_sum
    intro τ _
    let F (m : C p τ) : C' p τ := by
      refine ⟨m.val, ?_⟩
      obtain ⟨hv,hn,hc,hD,W,hW,hA⟩ := m.property.1
      exact ⟨W,Transport.imagePalette m.val,hW,hD,hv,hc,m.property.2,hA⟩
    have hf : Function.Injective F := by
      intro x y e
      apply Subtype.ext
      change (F x).val = (F y).val
      exact congrArg (fun z : C' p τ => z.val) e
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective F hf) (by positivity)
  have hI : (∑ τ : Equiv.Perm B, (Nat.card (C 1 τ):ℝ)/Bn) ≤ (2:ℝ)*Nat.card X/Bn := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := identity_generator_total P (fun m hm => hm.2.2.2.1)
    have hEq : Nat.card (Σ τ : Equiv.Perm B, C 1 τ) = ∑ τ, Nat.card (C 1 τ) := by
      exact @Nat.card_sigma _ _ _ (fun _ => by dsimp [C]; infer_instance)
    rw [hEq] at h
    exact_mod_cast h
  change (Nat.card A : ℝ)*(Fintype.card (Equiv.Perm G):ℝ)*(Fintype.card (Equiv.Perm B):ℝ)/Bn ≤ _
  rw [heq, ← Finset.sum_erase_add Finset.univ (fun p : Equiv.Perm G =>
    ∑ τ : Equiv.Perm B, (Nat.card (C p τ):ℝ)) (Finset.mem_univ 1), add_div]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  rw [add_comm]
  simpa only [div_eq_mul_inv] using add_le_add hI hE
end MO357489.PermutationOrbits
namespace MO357489.FreeCore
open scoped BigOperators
theorem dependent_fixed_sites_fraction {I : Type} [Fintype I] [DecidableEq I]
    (A : I → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (S : Finset I)
    (bad : (i : I) → A i → Prop)
    [∀ i, Fintype {v : A i // bad i v}]
    [Fintype {f : (∀ i, A i) // ∀ i ∈ S, bad i (f i)}]
    (hp : ∀ i, 0 < Fintype.card (A i))
    (b : ℝ) (_hb : 0 ≤ b)
    (hprob : ∀ i ∈ S, (Fintype.card {v : A i // bad i v} : ℝ) / (Fintype.card (A i) : ℝ) ≤ b) :
    (Fintype.card {f : (∀ i, A i) // ∀ i ∈ S, bad i (f i)} : ℝ) /
      (Fintype.card (∀ i, A i) : ℝ) ≤ b^S.card := by
  classical
  let R (i : I) := {v : A i // i ∈ S → bad i v}
  let (i : I) : Fintype (R i) := Fintype.ofFinite _
  let (i : I) : DecidableEq (R i) := Classical.decEq _
  let E : {f : (∀ i, A i) // ∀ i ∈ S, bad i (f i)} ≃ (∀ i, R i) :=
    { toFun f i := ⟨f.val i, f.property i⟩
      invFun g := ⟨fun i => (g i).val, fun i => (g i).property⟩
      left_inv f := by rfl
      right_inv g := by funext i; rfl }
  rw [Fintype.card_congr E, Fintype.card_pi, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  calc
    _ ≤ ∏ i : I, if i ∈ S then b else 1 := by
      apply Finset.prod_le_prod (fun i _ => by positivity)
      intro i _
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        have he : R i ≃ {v : A i // bad i v} :=
          ⟨fun v => ⟨v.val, v.property hi⟩, fun v => ⟨v.val, fun _ => v.property⟩,
            fun _ => rfl, fun _ => rfl⟩
        rw [Fintype.card_congr he]
        exact hprob i hi
      · rw [if_neg hi]
        have he : R i ≃ A i :=
          ⟨Subtype.val, fun v => ⟨v, fun hu => False.elim (hi hu)⟩, fun _ => rfl, fun _ => rfl⟩
        rw [Fintype.card_congr he, div_self (by exact_mod_cast (hp i).ne')]
    _ = _ := by
      rw [← Finset.prod_filter]
      simp
theorem union_probability {X W : Type} [Fintype X] [Fintype W]
    (bad : W → X → Prop) [∀ w, Fintype {x : X // bad w x}]
    [Fintype {x : X // ∃ w, bad w x}]
    (hp : 0 < Fintype.card X) (B : ℝ)
    (h : ∀ w, (Fintype.card {x : X // bad w x} : ℝ)/(Fintype.card X : ℝ) ≤ B) :
    (Fintype.card {x : X // ∃ w, bad w x} : ℝ)/(Fintype.card X : ℝ) ≤ Fintype.card W * B := by
  classical
  let g : {x : X // ∃ w, bad w x} → Σ w : W, {x : X // bad w x} :=
    fun x => ⟨Classical.choose x.property, ⟨x.val, Classical.choose_spec x.property⟩⟩
  have hg : Function.Injective g := by
    intro x y he
    exact Subtype.ext (congrArg (fun u : Σ w : W, {x : X // bad w x} => u.2.val) he)
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_sigma] at hcard
  have hp' : 0 < (Fintype.card X : ℝ) := by exact_mod_cast hp
  have hcard' : (Fintype.card {x : X // ∃ w, bad w x} : ℝ) ≤
      ∑ w : W, (Fintype.card {x : X // bad w x} : ℝ) := by exact_mod_cast hcard
  apply (div_le_iff₀ hp').2
  calc
    _ ≤ ∑ w : W, (Fintype.card {x : X // bad w x} : ℝ) := hcard'
    _ ≤ ∑ _w : W, B*(Fintype.card X : ℝ) :=
      Finset.sum_le_sum (fun w _ => (div_le_iff₀ hp').1 (h w))
    _ = _ := by simp [mul_assoc]
end MO357489.FreeCore
namespace MO357489.FreeCore
open scoped BigOperators
abbrev Line (G : Type) := Bool × G
def lineEmb {G : Type} (l : Line G) : G ↪ (G × G) :=
  ⟨fun x => if l.1 then (l.2,x) else (x,l.2), by
    intro x y h
    cases hb : l.1
    · have he := congrArg Prod.fst h; simpa [hb] using he
    · have he := congrArg Prod.snd h; simpa [hb] using he⟩
abbrev ChosenCols (G : Type) [Fintype G] [DecidableEq G] (k : ℕ) :=
  ↥((Finset.univ : Finset G).powersetCard k)
abbrev LineWitness (G C : Type) [Fintype G] [DecidableEq G] (k : ℕ) :=
  (Line G × C) × ChosenCols G k
abbrev BadLineEvent {G : Type} [Fintype G] [DecidableEq G] (C : Type)
    (A : G × G → Type) (bad : C → (i : G × G) → A i → Prop) (k : ℕ) :=
  {f : (∀ i, A i) // ∃ w : LineWitness G C k,
    ∀ i ∈ w.2.val.map (lineEmb w.1.1), bad w.1.2 i (f i)}
theorem line_event_probability {G C : Type} [Fintype G] [DecidableEq G] [Fintype C]
    (A : G × G → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (bad : C → (i : G × G) → A i → Prop)
    [∀ c i, Fintype {v : A i // bad c i v}]
    (k : ℕ) [Fintype (BadLineEvent C A bad k)]
    (hA : ∀ i, 0 < Fintype.card (A i))
    (b : ℝ) (hb : 0 ≤ b)
    (hprob : ∀ c i, (Fintype.card {v : A i // bad c i v} : ℝ)/(Fintype.card (A i) : ℝ) ≤ b) :
    (Fintype.card (BadLineEvent C A bad k) : ℝ)/(Fintype.card (∀ i, A i) : ℝ) ≤
      (2*(Fintype.card G : ℝ)*(Fintype.card C : ℝ)*2^(Fintype.card G))*b^k := by
  classical
  let W := LineWitness G C k
  let ev (w : W) (f : ∀ i, A i) := ∀ i ∈ w.2.val.map (lineEmb w.1.1), bad w.1.2 i (f i)
  let (w : W) : Fintype {f : (∀ i, A i) // ev w f} := Fintype.ofFinite _
  have hAll : 0 < Fintype.card (∀ i, A i) := by
    rw [Fintype.card_pi]
    exact Finset.prod_pos (fun i _ => hA i)
  have he (w : W) :
      (Fintype.card {f : (∀ i, A i) // ev w f} : ℝ)/(Fintype.card (∀ i, A i) : ℝ) ≤ b^k := by
    have hs : (w.2.val.map (lineEmb w.1.1)).card = k := by
      rw [Finset.card_map]
      exact (Finset.mem_powersetCard.1 w.2.property).2
    rw [← hs]
    exact dependent_fixed_sites_fraction A _ (bad w.1.2) hA b hb (fun i _ => hprob w.1.2 i)
  apply (union_probability ev hAll (b^k) he).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  have hW : Fintype.card W = 2*Fintype.card G*Fintype.card C*(Fintype.card G).choose k := by
    dsimp [W, LineWitness, Line, ChosenCols]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  have hn := Nat.mul_le_mul_left (2*Fintype.card G*Fintype.card C)
    (Nat.choose_le_two_pow (Fintype.card G) k)
  rw [hW]
  exact_mod_cast hn
end MO357489.FreeCore
namespace MO357489.FreeCore
def eligible {G : Type} [DecidableEq G] (W : Finset G) (i : G × G) : Bool :=
  decide (i.1 ∈ W ∨ i.2 ∈ W ∨ i.1 = i.2)
abbrev Cell {G : Type} [DecidableEq G] (q : ℕ) (W : Finset G) (i : G × G) :=
  Fin (q + if eligible W i then 2 else 0)
def marked {G : Type} [DecidableEq G] (q : ℕ) (W : Finset G) (i : G × G)
    (v : Cell q W i) : Prop := q ≤ v.val
def value {G : Type} [DecidableEq G] (q : ℕ) (W : Finset G) (i : G × G)
    (v : Cell q W i) : Fin q ⊕ G :=
  if h : v.val < q then .inl ⟨v.val,h⟩
  else if v.val = q then .inr i.1 else .inr i.2
theorem card_marked_le_two {G : Type} [DecidableEq G] (q : ℕ) (W : Finset G) (i : G × G)
    [Fintype {v : Cell q W i // marked q W i v}] :
    Fintype.card {v : Cell q W i // marked q W i v} ≤ 2 := by
  let f : {v : Cell q W i // marked q W i v} → Fin 2 := fun v =>
    ⟨v.val.val - q, by
      have h := v.val.isLt
      change v.val.val < q + if eligible W i then 2 else 0 at h
      have hb : v.val.val < q+2 := by
        by_cases he : eligible W i = true <;> simp [he] at h <;> omega
      omega⟩
  have hf : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    apply Fin.ext
    have h := congrArg Fin.val he
    change v.val.val - q = w.val.val - q at h
    have hv : q ≤ v.val.val := v.property
    have hw : q ≤ w.val.val := w.property
    omega
  simpa using Fintype.card_le_of_injective f hf
theorem card_value_le_two {G : Type} [DecidableEq G] (q : ℕ) (W : Finset G) (i : G × G)
    (c : Fin q ⊕ G) [Fintype {v : Cell q W i // value q W i v = c}] :
    Fintype.card {v : Cell q W i // value q W i v = c} ≤ 2 := by
  classical
  cases c with
  | inl d =>
    have hf (v : {v : Cell q W i // value q W i v = Sum.inl d}) : v.val.val = d.val := by
      have h := v.property
      by_cases hlt : v.val.val < q
      · simp [value, hlt] at h
        exact congrArg Fin.val h
      · simp [value, hlt] at h
        split at h <;> simp_all
    let f : {v : Cell q W i // value q W i v = Sum.inl d} → Fin 2 := fun _ => 0
    have hfin : Function.Injective f := by
      intro a b _
      exact Subtype.ext (Fin.ext ((hf a).trans (hf b).symm))
    simpa using Fintype.card_le_of_injective f hfin
  | inr g =>
    let : Fintype {v : Cell q W i // marked q W i v} := Fintype.ofFinite _
    let f : {v : Cell q W i // value q W i v = Sum.inr g} →
        {v : Cell q W i // marked q W i v} := fun v => ⟨v.val, by
          change q ≤ v.val.val
          by_contra h
          have hlt : v.val.val < q := by omega
          have hp := v.property
          simp [value, hlt] at hp⟩
    have hf : Function.Injective f := by
      intro v w h
      exact Subtype.ext (congrArg (fun u : {v : Cell q W i // marked q W i v} => u.val) h)
    exact (Fintype.card_le_of_injective f hf).trans (card_marked_le_two q W i)
theorem cell_probability_le_two_div_q {G : Type} [DecidableEq G] (q : ℕ) (W : Finset G) (i : G × G)
    (bad : Cell q W i → Prop) [Fintype {v : Cell q W i // bad v}]
    (hq : 0 < q) (hb : Fintype.card {v : Cell q W i // bad v} ≤ 2) :
    (Fintype.card {v : Cell q W i // bad v} : ℝ) / (Fintype.card (Cell q W i) : ℝ) ≤ 2/(q : ℝ) := by
  have hc : q ≤ Fintype.card (Cell q W i) := by
    simp only [Cell, Fintype.card_fin]
    exact Nat.le_add_right _ _
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hc' : (q : ℝ) ≤ Fintype.card (Cell q W i) := by exact_mod_cast hc
  have hb' : (Fintype.card {v : Cell q W i // bad v} : ℝ) ≤ 2 := by exact_mod_cast hb
  calc
    _ ≤ 2/(Fintype.card (Cell q W i) : ℝ) :=
      div_le_div_of_nonneg_right hb' (hq'.le.trans hc')
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hq' hc'
end MO357489.FreeCore
namespace MO357489.FreeCore
abbrev BadMarks {G : Type} [Fintype G] [DecidableEq G] (q : ℕ) (W : Finset G) (k : ℕ) :=
  BadLineEvent Unit (Cell q W) (fun _ => marked q W) k
abbrev BadConcentration {G : Type} [Fintype G] [DecidableEq G] (q : ℕ) (W : Finset G) (k : ℕ) :=
  BadLineEvent (Fin q ⊕ G) (Cell q W) (fun c i v => value q W i v = c) k
theorem marked_lines_probability {G : Type} [Fintype G] [DecidableEq G]
    (q : ℕ) (W : Finset G) (k : ℕ) [Fintype (BadMarks q W k)] (hq : 0 < q) :
    (Fintype.card (BadMarks q W k) : ℝ)/(Fintype.card (∀ i, Cell q W i) : ℝ) ≤
      (2*(Fintype.card G : ℝ)*2^(Fintype.card G))*(2/(q : ℝ))^k := by
  classical
  let (_ : Unit) (i : G × G) : Fintype {v : Cell q W i // marked q W i v} := Fintype.ofFinite _
  let (i : G × G) : Fintype {v : Cell q W i // marked q W i v} := Fintype.ofFinite _
  have hA (i : G × G) : 0 < Fintype.card (Cell q W i) := by
    simp only [Cell, Fintype.card_fin]
    omega
  have h := line_event_probability (C := Unit) (Cell q W) (fun _ => marked q W)
    k hA (2/(q : ℝ)) (by positivity) (fun _ i =>
      cell_probability_le_two_div_q q W i (marked q W i) hq (card_marked_le_two q W i))
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using h
theorem concentrated_lines_probability {G : Type} [Fintype G] [DecidableEq G]
    (q : ℕ) (W : Finset G) (k : ℕ) [Fintype (BadConcentration q W k)] (hq : 0 < q) :
    (Fintype.card (BadConcentration q W k) : ℝ)/(Fintype.card (∀ i, Cell q W i) : ℝ) ≤
      (2*(Fintype.card G : ℝ)*((q : ℝ)+Fintype.card G)*2^(Fintype.card G))*(2/(q : ℝ))^k := by
  classical
  let (c : Fin q ⊕ G) (i : G × G) : Fintype {v : Cell q W i // value q W i v = c} := Fintype.ofFinite _
  have hA (i : G × G) : 0 < Fintype.card (Cell q W i) := by
    simp only [Cell, Fintype.card_fin]
    omega
  have h := line_event_probability (C := Fin q ⊕ G) (Cell q W) (fun c i v => value q W i v = c)
    k hA (2/(q : ℝ)) (by positivity) (fun c i =>
      cell_probability_le_two_div_q q W i (fun v => value q W i v = c) hq
        (card_value_le_two q W i c))
  simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] using h
end MO357489.FreeCore
namespace MO357489.FreeCore
open scoped BigOperators
noncomputable def splitEmbedded {I J X : Type} (A : I → Type) (e : J ↪ I)
    (h : ∀ j, A (e j) ≃ X) :
    (∀ i, A i) ≃ ((J → X) × (∀ i : {i : I // i ∉ Set.range e}, A i.val)) := by
  classical
  let er := Equiv.ofInjective (e : J → I) e.injective
  let B (i : Set.range e) := A i.val
  exact (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) A).trans
    (Equiv.prodCongr ((Equiv.piCongrLeft B er).symm.trans (Equiv.piCongrRight h)) (Equiv.refl _))
theorem splitEmbedded_first {I J X : Type} (A : I → Type) (e : J ↪ I)
    (h : ∀ j, A (e j) ≃ X) (f : ∀ i, A i) (j : J) :
    ((splitEmbedded A e h f).1) j = h j (f (e j)) := by
  classical
  change h j (((Equiv.piCongrLeft (fun i : Set.range e => A i.val)
    (Equiv.ofInjective (e : J → I) e.injective)).symm (fun u => f u.val)) j) = _
  rw [Equiv.piCongrLeft_symm_apply]
  rfl
theorem product_projection_probability {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] (E : X ≃ Y × Z)
    (bad : Y → Prop) [Fintype {y : Y // bad y}]
    [Fintype {x : X // bad (E x).1}] (hz : 0 < Fintype.card Z) :
    (Fintype.card {x : X // bad (E x).1} : ℝ)/(Fintype.card X : ℝ) =
      (Fintype.card {y : Y // bad y} : ℝ)/(Fintype.card Y : ℝ) := by
  let F : {x : X // bad (E x).1} ≃ ({y : Y // bad y} × Z) :=
    { toFun x := (⟨(E x.val).1,x.property⟩,(E x.val).2)
      invFun yz := ⟨E.symm (yz.1.val,yz.2),by simpa only [Equiv.apply_symm_apply] using yz.1.property⟩
      left_inv x := Subtype.ext (E.symm_apply_apply x.val)
      right_inv yz := by
        rcases yz with ⟨y,z⟩
        apply Prod.ext
        · apply Subtype.ext; simp
        · simp }
  rw [Fintype.card_congr F, Fintype.card_congr E, Fintype.card_prod, Fintype.card_prod]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast hz.ne')
theorem embedded_projection_probability {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J]
    (A : I → Type) [∀ i, Fintype (A i)]
    (e : J ↪ I) (h : ∀ j, A (e j) ≃ X)
    (hp : ∀ i, 0 < Fintype.card (A i))
    (bad : (J → X) → Prop) [hB : Fintype {g : J → X // bad g}]
    [hLift : Fintype {f : (∀ i, A i) // bad (fun j => h j (f (e j)))}] :
    (Fintype.card {f : (∀ i, A i) // bad (fun j => h j (f (e j)))} : ℝ)/
      (Fintype.card (∀ i, A i) : ℝ) =
      (Fintype.card {g : J → X // bad g} : ℝ)/(Fintype.card (J → X) : ℝ) := by
  classical
  let E := splitEmbedded A e h
  let Z := ∀ i : {i : I // i ∉ Set.range e}, A i.val
  let : Fintype {i : I // i ∉ Set.range e} := Fintype.ofFinite _
  let : Fintype {f : (∀ i, A i) // bad (E f).1} := Fintype.ofFinite _
  have hZ : 0 < Fintype.card Z := by
    rw [Fintype.card_pi]
    exact Finset.prod_pos (fun i _ => hp i.val)
  let F : {f : (∀ i, A i) // bad (fun j => h j (f (e j)))} ≃
      {f : (∀ i, A i) // bad (E f).1} :=
    Equiv.subtypeEquivProp (by
      funext f
      have he : (fun j => h j (f (e j))) = (E f).1 :=
        funext (fun j => (splitEmbedded_first A e h f j).symm)
      rw [he])
  rw [Fintype.card_congr F]
  exact product_projection_probability E bad hZ
end MO357489.FreeCore
namespace MO357489.FreeCore
variable {G : Type}
abbrev Cross (I P : Finset G) := ((↥I × ↥P) ⊕ (↥P × ↥I))
def crossPoint (I P : Finset G) : Cross I P → G × G
  | .inl x => (x.1.val,x.2.val)
  | .inr x => (x.1.val,x.2.val)
def crossEmb {G : Type} (I P : Finset G) (hIP : Disjoint I P) : Cross I P ↪ G × G :=
  ⟨crossPoint I P, by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        simp only [crossPoint, Prod.mk.injEq] at h
        exact congrArg Sum.inl (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
      | inr y =>
        simp only [crossPoint, Prod.mk.injEq] at h
        exact False.elim (Finset.disjoint_left.1 hIP x.1.property (h.1 ▸ y.1.property))
    | inr x =>
      cases y with
      | inl y =>
        simp only [crossPoint, Prod.mk.injEq] at h
        exact False.elim (Finset.disjoint_left.1 hIP y.1.property (h.1 ▸ x.1.property))
      | inr y =>
        simp only [crossPoint, Prod.mk.injEq] at h
        exact congrArg Sum.inr (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))⟩
theorem eligible_cross_false {G : Type} [DecidableEq G] (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (j : Cross I P) : eligible W (crossEmb I P hIP j) = false := by
  apply decide_eq_false
  intro hb
  cases j with
  | inl x =>
    change x.1.val ∈ W ∨ x.2.val ∈ W ∨ x.1.val = x.2.val at hb
    rcases hb with h | h | h
    · exact Finset.disjoint_left.1 hIW x.1.property h
    · exact Finset.disjoint_left.1 hPW x.2.property h
    · exact Finset.disjoint_left.1 hIP x.1.property (h ▸ x.2.property)
  | inr x =>
    change x.1.val ∈ W ∨ x.2.val ∈ W ∨ x.1.val = x.2.val at hb
    rcases hb with h | h | h
    · exact Finset.disjoint_left.1 hPW x.1.property h
    · exact Finset.disjoint_left.1 hIW x.2.property h
    · exact Finset.disjoint_left.1 hIP x.2.property (h ▸ x.1.property)
def crossPalette {G : Type} [DecidableEq G] (q : ℕ) (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (j : Cross I P) : Cell q W (crossEmb I P hIP j) ≃ Fin q :=
  finCongr (by simp [eligible_cross_false I P W hIP hIW hPW j])
def crossRead {G : Type} [DecidableEq G] (q : ℕ) (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (f : ∀ i, Cell q W i) : Cross I P → Fin q :=
  fun j => crossPalette q I P W hIP hIW hPW j (f (crossEmb I P hIP j))
end MO357489.FreeCore
namespace MO357489
theorem card_avoid_color {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    (R : I → Prop) [DecidablePred R]
    [Fintype { i // R i }] [Fintype { i // ¬ R i }]
    (color : C) [Fintype {f : I → C // ∀ i, R i → f i ≠ color}] :
    Fintype.card {f : I → C // ∀ i, R i → f i ≠ color} =
      (Fintype.card C - 1)^(Fintype.card { i // R i }) *
         (Fintype.card C)^(Fintype.card { i // ¬ R i }) := by
  classical
  let Y := { c : C // c ≠ color }
  let E : {f : I → C // ∀ i, R i → f i ≠ color} ≃
    (({ i // R i } → Y) × ({ i // ¬ R i } → C)) :=
    { toFun := fun f =>
        (fun i => ⟨f.val i.val, f.property i.val i.property⟩, fun i => f.val i.val)
      invFun := fun g => ⟨fun i => if hi : R i then (g.1 ⟨i,hi⟩).val else g.2 ⟨i,hi⟩,
        by intro i hi; dsimp; rw [dif_pos hi]; exact (g.1 ⟨i,hi⟩).property⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        by_cases hi : R i <;> simp [hi]
      right_inv := by
        intro g
        apply Prod.ext
        · funext i; apply Subtype.ext; simp [i.property]
        · funext i; simp [i.property] }
  have hc : Fintype.card Y = Fintype.card C - 1 := by
    change Fintype.card {c : C // ¬ c = color} = _
    rw [Fintype.card_subtype_compl (fun c : C => c = color)]
    simp
  rw [Fintype.card_congr E, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hc]
end MO357489
open scoped BigOperators
namespace MO357489
theorem card_misses_some_color {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    (R : I → Prop) [DecidablePred R]
    [Fintype { i // R i }] [Fintype { i // ¬ R i }]
    [Fintype {f : I → C // ∃ c, ∀ i, R i → f i ≠ c}] :
    Fintype.card {f : I → C // ∃ c, ∀ i, R i → f i ≠ c} ≤
      Fintype.card C * ((Fintype.card C - 1)^(Fintype.card { i // R i }) *
         (Fintype.card C)^(Fintype.card { i // ¬ R i })) := by
  classical
  let (c : C) : Fintype {f : I → C // ∀ i, R i → f i ≠ c} := Fintype.ofFinite _
  have h := card_union_le (fun (c : C) (f : I → C) => ∀ i, R i → f i ≠ c)
  simpa only [card_avoid_color, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using h
end MO357489
namespace MO357489
theorem card_surjections_lower {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    [Fintype {f : I → C // Function.Surjective f}] :
    Fintype.card C^(Fintype.card I) - Fintype.card C*(Fintype.card C-1)^(Fintype.card I)
    ≤ Fintype.card {f : I → C // Function.Surjective f} := by
  classical
  let (f : I → C) : Decidable (Function.Surjective f) := Classical.propDecidable _
  let : Fintype {f : I → C // ¬Function.Surjective f} := Fintype.ofFinite _
  let : Fintype {f : I → C // ∃ c, ∀ i, True → f i ≠ c} := Fintype.ofFinite _
  have eqp : (fun f : I → C => ¬Function.Surjective f) =
      (fun f : I → C => ∃ c, ∀ i, True → f i ≠ c) := by
    funext f
    apply propext
    simp [Function.Surjective, Classical.not_forall]
  have hcard := Fintype.card_congr (Equiv.subtypeEquivProp eqp)
  have hub := card_misses_some_color (I := I) (C := C) (fun _ => True)
  have htrue : Fintype.card { _i : I // True } = Fintype.card I :=
    Fintype.card_congr ⟨Subtype.val, fun i => ⟨i,trivial⟩, fun _ => rfl, fun _ => rfl⟩
  have hfalse : Fintype.card { _i : I // ¬ True } = 0 := by
    have : IsEmpty { _i : I // ¬ True } := ⟨fun i => i.property trivial⟩
    exact Fintype.card_eq_zero
  rw [← hcard, htrue, hfalse, pow_zero, Nat.mul_one] at hub
  rw [Fintype.card_subtype_compl, Fintype.card_fun] at hub
  omega
end MO357489
namespace MO357489
open scoped BigOperators
theorem rectangle_single_support_budget (q N r m : ℕ) (hm : m ≤ r) (hr : r ≤ N) :
    (q-1)^r * q^(N-r) ≤ (q-1)^m * q^(N-m) := by
  have a : r = m+(r-m) := by omega
  have b : N-m = (r-m)+(N-r) := by omega
  calc
    (q-1)^r * q^(N-r) = ((q-1)^m * (q-1)^(r-m)) * q^(N-r) := by
      rw [← pow_add, ← a]
    _ ≤ ((q-1)^m * q^(r-m)) * q^(N-r) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = (q-1)^m * q^(N-m) := by rw [Nat.mul_assoc, ← pow_add, ← b]
theorem forbidden_support_count {X C W : Type}
    [Fintype X] [Fintype C] [DecidableEq C] [Fintype W]
    (R : W → X → Prop) (c : W → C) [∀ w, DecidablePred (R w)]
    [∀ w, Fintype {x // R w x}] [∀ w, Fintype {x // ¬ R w x}]
    [Fintype {f : X → C // ∃ w, ∀ x, R w x → f x ≠ c w}]
    (m : ℕ) (hm : ∀ w, m ≤ Fintype.card {x // R w x}) :
    Fintype.card {f : X → C // ∃ w, ∀ x, R w x → f x ≠ c w} ≤
      Fintype.card W * ((Fintype.card C-1)^m * (Fintype.card C)^(Fintype.card X-m)) := by
  classical
  let (w : W) : Fintype {f : X → C // ∀ x, R w x → f x ≠ c w} := Fintype.ofFinite _
  calc
    _ ≤ ∑ w : W, Fintype.card {f : X → C // ∀ x, R w x → f x ≠ c w} :=
      card_union_le (fun w (f : X → C) => ∀ x, R w x → f x ≠ c w)
    _ ≤ ∑ _w : W, ((Fintype.card C-1)^m * (Fintype.card C)^(Fintype.card X-m)) := by
      apply Finset.sum_le_sum
      intro w _
      rw [card_avoid_color (R w) (c w)]
      have hle : Fintype.card {x // R w x} ≤ Fintype.card X :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hcompl : Fintype.card {x // ¬ R w x} = Fintype.card X - Fintype.card {x // R w x} :=
        Fintype.card_subtype_compl (R w)
      rw [hcompl]
      exact rectangle_single_support_budget _ _ _ _ (hm w) hle
    _ = _ := by simp
end MO357489
namespace MO357489
abbrev PivotCell (I P : Type) := (I × P) ⊕ (P × I)
abbrev PivotWitness (I P C : Type) (j k : ℕ) :=
    { b : Finset I × Finset P // j ≤ b.1.card ∧ k ≤ b.2.card } × Bool × C
def pivotRect {I P C : Type} [DecidableEq I] [DecidableEq P] {j k : ℕ}
    (w : PivotWitness I P C j k) : PivotCell I P → Prop
  | .inl x => w.2.1 = false ∧ x.1 ∈ w.1.val.1 ∧ x.2 ∈ w.1.val.2
  | .inr x => w.2.1 = true ∧ x.2 ∈ w.1.val.1 ∧ x.1 ∈ w.1.val.2
theorem pivot_rect_size {I P C : Type} [DecidableEq I] [DecidableEq P] {j k : ℕ}
    (w : PivotWitness I P C j k)
    [Fintype { x : PivotCell I P // pivotRect w x }] :
    j*k ≤ Fintype.card { x : PivotCell I P // pivotRect w x } := by
  classical
  have hh : j*k ≤ w.1.val.1.card*w.1.val.2.card := Nat.mul_le_mul w.1.property.1 w.1.property.2
  let f : w.1.val.1 × w.1.val.2 → { x : PivotCell I P // pivotRect w x } :=
    fun x => if h : w.2.1 = false then
      ⟨.inl (x.1, x.2), h, x.1.property, x.2.property⟩
    else ⟨.inr (x.2, x.1), by cases hb : w.2.1 <;> simp_all, x.1.property, x.2.property⟩
  have hf : Function.Injective f := by
    intro a b e
    have he := congrArg Subtype.val e
    apply Prod.ext
    all_goals
      apply Subtype.ext
      by_cases h : w.2.1 = false
      · simp [f, h] at he
        simp_all
      · simp [f, h] at he
        simp_all
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hc
  exact hh.trans hc
theorem pivot_rectangle_exception_count {I P C : Type} [Fintype I] [Fintype P] [Fintype C]
    [DecidableEq I] [DecidableEq P] [DecidableEq C] (j k : ℕ)
    [Fintype {f : PivotCell I P → C // ∃ w : PivotWitness I P C j k,
      ∀ x, pivotRect w x → f x ≠ w.2.2}] :
    Fintype.card {f : PivotCell I P → C // ∃ w : PivotWitness I P C j k,
      ∀ x, pivotRect w x → f x ≠ w.2.2} ≤
      (2 ^ (Fintype.card I + Fintype.card P) * 2 * Fintype.card C) *
        ((Fintype.card C-1)^(j*k) *
          (Fintype.card C)^(2*Fintype.card I*Fintype.card P-j*k)) := by
  classical
  let W := PivotWitness I P C j k
  let : Fintype W := Fintype.ofFinite _
  let X := PivotCell I P
  let R (w : W) (x : X) := pivotRect w x
  let (w : W) : DecidablePred (R w) := Classical.decPred _
  let (w : W) : Fintype {x : X // R w x} := Fintype.ofFinite _
  let (w : W) : Fintype {x : X // ¬ R w x} := Fintype.ofFinite _
  have hs (w : W) : j*k ≤ Fintype.card {x : X // R w x} := pivot_rect_size w
  have h := forbidden_support_count (X := X) R (fun w => w.2.2) (j*k) hs
  have hW : Fintype.card W ≤ 2 ^ (Fintype.card I + Fintype.card P) * 2 * Fintype.card C := by
    have e : Function.Injective (fun w : W => (w.1.val, w.2.1, w.2.2)) := by
      intro x y hxy
      apply Prod.ext
      · apply Subtype.ext; exact congrArg Prod.fst hxy
      · exact congrArg (fun z : (Finset I × Finset P) × Bool × C => z.2) hxy
    have hb := Fintype.card_le_of_injective _ e
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset,
        Fintype.card_finset, Fintype.card_bool] at hb
    simpa [pow_add, Nat.mul_assoc] using hb
  have hx : Fintype.card X = 2*Fintype.card I*Fintype.card P := by
    dsimp [X, PivotCell]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
    rw [Nat.mul_comm (Fintype.card P) (Fintype.card I), ← two_mul]
    ac_rfl
  rw [hx] at h
  exact h.trans (Nat.mul_le_mul_right _ hW)
end MO357489
open Filter Topology
namespace MO357489
theorem one_sub_pow_le_exp (x : ℝ) (m : ℕ) (hx : x ≤ 1) :
    (1 - x)^m ≤ Real.exp (-(m : ℝ) * x) := by
  calc
    (1-x)^m ≤ Real.exp (-x)^m :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx) (Real.one_sub_le_exp_neg x) _
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
theorem missing_color_relative_bound
    (q : ℝ) (N m : ℕ) (hq : 1 ≤ q) (hm : m ≤ N) :
    (q - 1)^m * q^(N-m) ≤ q^N * Real.exp (-(m : ℝ)/q) := by
  have hq' : 0 < q := by linarith
  have hx : 1/q ≤ 1 := (div_le_iff₀ hq').2 (by simpa using hq)
  have hfactor : q - 1 = q * (1 - 1/q) := by
    field_simp
  have hrew : (q - 1)^m * q^(N-m) = q^N * (1-1/q)^m := by
    rw [hfactor, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le hm]
  rw [hrew]
  have h := one_sub_pow_le_exp (1/q) m hx
  rw [mul_one_div] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)
end MO357489
namespace MO357489
abbrev PivotBad (I P C : Type) [DecidableEq I] [DecidableEq P] (j k : ℕ) :=
  {f : PivotCell I P → C // ∃ w : PivotWitness I P C j k,
    ∀ x, pivotRect w x → f x ≠ w.2.2}
theorem pivot_rectangle_relative_exp {I P C : Type} [Fintype I] [Fintype P] [Fintype C]
    [DecidableEq I] [DecidableEq P] [DecidableEq C] (j k : ℕ) [hPivotBad : Fintype (PivotBad I P C j k)]
    (hq : 1 ≤ Fintype.card C)
    (hn : j*k ≤ 2*Fintype.card I*Fintype.card P) :
    (Fintype.card (PivotBad I P C j k) : ℝ) /
        (Fintype.card C : ℝ)^(2*Fintype.card I*Fintype.card P) ≤
      2^(Fintype.card I+Fintype.card P) * 2 * Fintype.card C *
        Real.exp (-(j*k : ℝ)/Fintype.card C) := by
  let q : ℕ := Fintype.card C
  let N : ℕ := 2*Fintype.card I*Fintype.card P
  let H : ℝ := 2^(Fintype.card I+Fintype.card P) * 2 * q
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hcount := pivot_rectangle_exception_count (I := I) (P := P) (C := C) j k
  have hcast :
      (Fintype.card (PivotBad I P C j k) : ℝ) ≤
        H * (((q : ℝ)-1)^(j*k) * (q : ℝ)^(N-j*k)) := by
    unfold H N q
    exact_mod_cast hcount
  have h := missing_color_relative_bound (q : ℝ) N (j*k) hq' hn
  have hb := mul_le_mul_of_nonneg_left h (by unfold H; positivity : 0 ≤ H)
  have hd : 0 < (q : ℝ)^N := pow_pos hq0 _
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ H * (((q : ℝ)-1)^(j*k) * (q : ℝ)^(N-j*k)) := hcast
    _ ≤ H * ((q : ℝ)^N * Real.exp (-(↑(j*k) : ℝ)/q)) := hb
    _ = _ := by
      push_cast
      dsimp [H, q]
      ring
end MO357489
namespace MO357489
theorem pivot_rectangle_collar_budget (a q : ℝ) (i j k : ℕ)
    (ha : (1 : ℝ) ≤ a) (hq : (1 : ℝ) ≤ q) (hqa : q ≤ a) (hi : (i : ℝ) ≤ a)
    (hj : a/3 ≤ (j : ℝ)) (hk : a/9 ≤ (k : ℝ))
    (hcollar : (9/5 : ℝ)*q*Real.log q ≤ a) :
    2^i * 2 * q * Real.exp (-(j*k : ℝ)/q) ≤
      Real.exp (-(1/15 : ℝ)*a*Real.log q + 3*a) := by
  have hq0 : 0 < q := by linarith
  have hl2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlq := Real.log_le_sub_one_of_pos hq0
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hab : 0 ≤ a/9 := by linarith
  have hab' : 0 ≤ a/3 := by linarith
  have hmk : a/3*(a/9) ≤ (j : ℝ)*k :=
    mul_le_mul hj hk hab hj0
  have hscaled : ((1/15 : ℝ)*a*Real.log q)*q ≤ a/3*(a/9) := by
    have h0 := mul_le_mul_of_nonneg_left hcollar (show 0 ≤ a/27 by linarith)
    nlinarith only [h0]
  have hcost : (1/15 : ℝ)*a*Real.log q ≤ ((j : ℝ)*k)/q :=
    (le_div_iff₀ hq0).2 (hscaled.trans hmk)
  have hs2 := mul_le_mul_of_nonneg_left hl2 hi0
  have he : (i : ℝ)*Real.log 2 + Real.log 2 + Real.log q - ((j : ℝ)*k)/q ≤
      -(1/15 : ℝ)*a*Real.log q + 3*a := by linarith
  have hn : (2 : ℝ)^i = Real.exp ((i : ℝ)*Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    _ = Real.exp ((i : ℝ)*Real.log 2 + Real.log 2 + Real.log q - ((j : ℝ)*k)/q) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add]
      rw [Real.exp_log hq0, Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← hn]
      push_cast
      ring
    _ ≤ _ := Real.exp_le_exp.2 he
end MO357489
namespace MO357489
theorem pivot_rectangle_collar_exp {I P C : Type} [Fintype I] [Fintype P] [Fintype C]
    [DecidableEq I] [DecidableEq P] [DecidableEq C] (j k : ℕ) [hPivotBad : Fintype (PivotBad I P C j k)]
    (a : ℝ) (hq : 1 ≤ Fintype.card C)
    (ha : (1 : ℝ) ≤ a) (hqa : (Fintype.card C : ℝ) ≤ a)
    (hi : ((Fintype.card I + Fintype.card P : ℕ) : ℝ) ≤ a)
    (hj : a/3 ≤ (j : ℝ)) (hk : a/9 ≤ (k : ℝ))
    (hcollar : (9/5 : ℝ)*(Fintype.card C : ℝ)*Real.log (Fintype.card C : ℝ) ≤ a)
    (hn : j*k ≤ 2*Fintype.card I*Fintype.card P) :
    (Fintype.card (PivotBad I P C j k) : ℝ) /
        (Fintype.card C : ℝ)^(2*Fintype.card I*Fintype.card P) ≤
      Real.exp (-(1/15 : ℝ)*a*Real.log (Fintype.card C : ℝ) + 3*a) :=
  (pivot_rectangle_relative_exp (I := I) (P := P) (C := C) j k hq hn).trans
    (pivot_rectangle_collar_budget a (Fintype.card C) (Fintype.card I+Fintype.card P) j k
      ha (by exact_mod_cast hq) hqa hi hj hk hcollar)
end MO357489
namespace MO357489.PivotGraph
open scoped BigOperators
abbrev Vert (D : Type) := D ⊕ D
def edge {D T : Type} (f : T → D × D) (u v : Vert D) : Prop :=
  ∃ t, (u = .inl (f t).1 ∧ v = .inr (f t).2) ∨ (v = .inl (f t).1 ∧ u = .inr (f t).2)
def Connected {D T : Type} (f : T → D × D) : Prop :=
  ∀ (u v : Vert D), Relation.ReflTransGen (edge f) u v
def Avoids {D T : Type} (f : T → D × D) (S : Finset (Vert D)) : Prop :=
  ∀ t, Sum.inl (f t).1 ∈ S ↔ Sum.inr (f t).2 ∈ S
theorem smallCut_of_not_connected {D T : Type} [Fintype D] [DecidableEq D]
    (f : T → D × D) (h : ¬ Connected f) :
    ∃ S : Finset (Vert D), (0 < S.card ∧ S.card ≤ Fintype.card D) ∧ Avoids f S := by
  classical
  obtain ⟨u, hu0⟩ := not_forall.mp h
  obtain ⟨v, huv⟩ := not_forall.mp hu0
  let S : Finset (Vert D) := Finset.univ.filter (Relation.ReflTransGen (edge f) u)
  have hmem (w : Vert D) : w ∈ S ↔ Relation.ReflTransGen (edge f) u w := by simp [S]
  have hu : u ∈ S := (hmem _).2 .refl
  have hv : v ∉ S := fun he => huv ((hmem _).1 he)
  have hz : Avoids f S := by
    intro t
    constructor <;> intro hst
    · exact (hmem _).2 (((hmem _).1 hst).tail ⟨t, Or.inl ⟨rfl,rfl⟩⟩)
    · exact (hmem _).2 (((hmem _).1 hst).tail ⟨t, Or.inr ⟨rfl,rfl⟩⟩)
  by_cases hs : S.card ≤ Fintype.card D
  · exact ⟨S, ⟨Finset.card_pos.2 ⟨u,hu⟩, hs⟩, hz⟩
  · refine ⟨Sᶜ, ⟨Finset.card_pos.2 ⟨v, by simp [hv]⟩, ?_⟩, ?_⟩
    · rw [Finset.card_compl, Fintype.card_sum]
      omega
    · intro t
      simpa only [Finset.mem_compl] using not_congr (hz t)
def allowedEdges {D : Type} [Fintype D] [DecidableEq D]
    (S : Finset (Vert D)) : Finset (D × D) :=
    (S.toLeft ×ˢ S.toRight) ∪ (S.toLeftᶜ ×ˢ S.toRightᶜ)
theorem mem_allowedEdges {D : Type} [Fintype D] [DecidableEq D]
    (S : Finset (Vert D)) (p : D × D) :
    p ∈ allowedEdges S ↔ (Sum.inl p.1 ∈ S ↔ Sum.inr p.2 ∈ S) := by
  simp only [allowedEdges, Finset.mem_union, Finset.mem_product, Finset.mem_toLeft,
    Finset.mem_toRight, Finset.mem_compl]
  tauto
theorem allowedEdges_card {D : Type} [Fintype D] [DecidableEq D]
    (S : Finset (Vert D)) :
    (allowedEdges S).card = S.toLeft.card*S.toRight.card +
      (Fintype.card D-S.toLeft.card)*(Fintype.card D-S.toRight.card) := by
  unfold allowedEdges
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    Finset.card_compl, Finset.card_compl]
  apply Finset.disjoint_left.2
  intro a h₁ h₂
  simp only [Finset.mem_product, Finset.mem_compl] at h₁ h₂
  exact h₂.1 h₁.1
theorem avoid_fixed_card {D T : Type} [Fintype D] [DecidableEq D] [Fintype T]
    (S : Finset (Vert D)) [Fintype {f : T → D × D // Avoids f S}] :
    Fintype.card {f : T → D × D // Avoids f S} = (allowedEdges S).card^(Fintype.card T) := by
  classical
  let E : {f : T → D × D // Avoids f S} ≃ (T → allowedEdges S) :=
    { toFun := fun f t => ⟨f.val t, (mem_allowedEdges S _).2 (f.property t)⟩
      invFun := fun g => ⟨fun t => (g t).val, fun t => (mem_allowedEdges S _).1 (g t).property⟩
      left_inv := by intro f; rfl
      right_inv := by intro g; rfl }
  rw [Fintype.card_congr E, Fintype.card_fun, Fintype.card_coe]
end MO357489.PivotGraph
namespace MO357489.PivotGraph
open scoped BigOperators
abbrev CutAt (D : Type) [Fintype D] [DecidableEq D] (s : ℕ) :=
  ↥((Finset.univ : Finset (Vert D)).powersetCard s)
theorem card_cutAt (D : Type) [Fintype D] [DecidableEq D] (s : ℕ) :
    Fintype.card (CutAt D s) = (2*Fintype.card D).choose s := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, two_mul]
abbrev ChosenCut (D : Type) [Fintype D] [DecidableEq D] :=
  Σ (s : Fin (Fintype.card D)), CutAt D (s.val+1)
theorem disconnected_cut_union_bound {D T : Type} [Fintype D] [DecidableEq D] [Fintype T]
    [Fintype {f : T → D × D // ¬ Connected f}] :
    Fintype.card {f : T → D × D // ¬ Connected f} ≤
      ∑ (s : Fin (Fintype.card D)), ∑ (S : CutAt D (s.val+1)),
        (allowedEdges S.val).card^(Fintype.card T) := by
  classical
  let W := ChosenCut D
  let (w : W) : Fintype {f : T → D × D // Avoids f w.2.val} := Fintype.ofFinite _
  let : Fintype {f : T → D × D // ∃ w : W, Avoids f w.2.val} := Fintype.ofFinite _
  let g : {f : T → D × D // ¬ Connected f} → {f : T → D × D // ∃ w : W, Avoids f w.2.val} :=
    fun f => ⟨f.val, by
      obtain ⟨S, ⟨hp, hle⟩, ha⟩ := smallCut_of_not_connected f.val f.property
      let s : Fin (Fintype.card D) := ⟨S.card - 1, by omega⟩
      have hs : S.card = s.val + 1 := by dsimp [s]; omega
      have hg : S ∈ (Finset.univ : Finset (Vert D)).powersetCard (s.val+1) := by
        simp [Finset.mem_powersetCard, hs]
      exact ⟨⟨s, ⟨S, hg⟩⟩, ha⟩⟩
  have h₁ := Fintype.card_le_of_injective g
    (fun _ _ h => Subtype.ext (congrArg (fun z : {f : T → D × D // ∃ w : W, Avoids f w.2.val} => z.val) h))
  have h₂ := card_union_le (fun (w : W) (f : T → D × D) => Avoids f w.2.val)
  apply h₁.trans (h₂.trans _)
  simp only [avoid_fixed_card]
  exact le_of_eq (Fintype.sum_sigma _)
end MO357489.PivotGraph
namespace MO357489.PivotGraph
theorem allowedEdges_real_formula {D : Type} [Fintype D] [DecidableEq D]
    (S : Finset (Vert D)) :
    ((allowedEdges S).card : ℝ) = (Fintype.card D : ℝ)^2 -
      (Fintype.card D : ℝ)*(S.card : ℝ) + 2*(S.toLeft.card : ℝ)*(S.toRight.card : ℝ) := by
  have hl := Finset.card_le_univ (s := S.toLeft)
  have hr := Finset.card_le_univ (s := S.toRight)
  have hf := congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_toLeft_add_card_toRight (u := S))
  push_cast at hf
  rw [allowedEdges_card]
  push_cast [Nat.cast_sub hl, Nat.cast_sub hr]
  rw [← hf]
  ring
theorem crossingFraction_lower {D : Type} [Fintype D] [DecidableEq D]
    (S : Finset (Vert D)) (hq : 0 < Fintype.card D) :
    (S.card : ℝ) / (Fintype.card D : ℝ) - (S.card : ℝ)^2 / (2*(Fintype.card D : ℝ)^2) ≤
      1 - ((allowedEdges S).card : ℝ) / (Fintype.card D : ℝ)^2 := by
  let q := (Fintype.card D : ℝ)
  have hq' : 0 < q := by dsimp [q]; exact_mod_cast hq
  have hqden : 0 < q^2 := pow_pos hq' _
  have hf := congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_toLeft_add_card_toRight (u := S))
  push_cast at hf
  rw [allowedEdges_real_formula]
  change (S.card : ℝ) / q - (S.card : ℝ)^2 / (2*q^2) ≤
      1 - (q^2 - q*(S.card : ℝ) + 2*(S.toLeft.card : ℝ)*(S.toRight.card : ℝ))/q^2
  have hlin : 4*(S.toLeft.card : ℝ)*(S.toRight.card : ℝ) ≤ (S.card : ℝ)^2 := by
    rw [← hf]
    nlinarith [sq_nonneg ((S.toLeft.card : ℝ) - (S.toRight.card : ℝ))]
  apply (mul_le_mul_iff_right₀ hqden).1
  field_simp
  nlinarith
end MO357489.PivotGraph
namespace MO357489.PivotGraph
open scoped BigOperators
theorem allowedEdges_fraction_exp {D : Type} [Fintype D] [DecidableEq D]
    (S : Finset (Vert D)) (m : ℕ) (hq : 0 < Fintype.card D) :
    (((allowedEdges S).card : ℝ)/(Fintype.card D : ℝ)^2)^m ≤
      Real.exp (-(m : ℝ)*((S.card : ℝ)/(Fintype.card D : ℝ) -
        (S.card : ℝ)^2 / (2*(Fintype.card D : ℝ)^2))) := by
  let q := (Fintype.card D : ℝ)
  let x := (S.card : ℝ)/q - (S.card : ℝ)^2/(2*q^2)
  have hcross : x ≤ 1 - ((allowedEdges S).card : ℝ)/q^2 := crossingFraction_lower S hq
  have hleft : ((allowedEdges S).card : ℝ)/q^2 ≤ Real.exp (-x) :=
    (by linarith : ((allowedEdges S).card : ℝ)/q^2 ≤ 1-x).trans (Real.one_sub_le_exp_neg x)
  calc
    _ ≤ Real.exp (-x)^m := pow_le_pow_left₀ (by positivity) hleft _
    _ = _ := by change Real.exp (-x)^m = Real.exp (-(m : ℝ)*x)
                rw [← Real.exp_nat_mul]
                ring_nf
private theorem sum_div_real {X : Type} (J : Finset X) (f : X → ℝ) (c : ℝ) :
    (∑ j ∈ J, f j)/c = ∑ j ∈ J, f j/c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
theorem disconnected_probability_cut_sum {D T : Type} [Fintype D] [DecidableEq D] [Fintype T]
    [Fintype {f : T → D × D // ¬ Connected f}] (hq : 0 < Fintype.card D) :
    (Fintype.card {f : T → D × D // ¬ Connected f} : ℝ) /
      ((Fintype.card D : ℝ)^2)^(Fintype.card T) ≤
      ∑ s : Fin (Fintype.card D),
        (((2*Fintype.card D).choose (s.val+1) : ℕ) : ℝ) *
        Real.exp (-(Fintype.card T : ℝ)*(((s.val+1 : ℕ) : ℝ)/(Fintype.card D : ℝ) -
          ((s.val+1 : ℕ) : ℝ)^2/(2*(Fintype.card D : ℝ)^2))) := by
  classical
  let q : ℝ := Fintype.card D
  let m : ℕ := Fintype.card T
  have hq' : 0 < q := by dsimp [q]; exact_mod_cast hq
  have hu : (Fintype.card {f : T → D × D // ¬ Connected f} : ℝ) ≤
      ∑ s : Fin (Fintype.card D), ∑ S : CutAt D (s.val+1),
        ((allowedEdges S.val).card : ℝ)^m := by
    dsimp [m]
    exact_mod_cast (disconnected_cut_union_bound (D := D) (T := T))
  apply le_trans (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (q^2)^m))
  rw [sum_div_real]
  apply Finset.sum_le_sum
  intro s hs
  rw [sum_div_real]
  let x : ℝ := Real.exp (-(m : ℝ)*(((s.val+1 : ℕ) : ℝ)/q - ((s.val+1 : ℕ) : ℝ)^2/(2*q^2)))
  have hb : (∑ S : CutAt D (s.val+1), ((allowedEdges S.val).card : ℝ)^m / (q^2)^m) ≤
      ∑ _S : CutAt D (s.val+1), x := by
    apply Finset.sum_le_sum
    intro S _
    rw [← div_pow]
    have hcard : S.val.card = s.val+1 := (Finset.mem_powersetCard.1 S.property).2
    have h := allowedEdges_fraction_exp S.val m hq
    rw [hcard] at h
    exact h
  apply hb.trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cutAt]
 
end MO357489.PivotGraph
namespace MO357489.PivotGraph
open scoped BigOperators
theorem cut_term_split (q s : ℕ) (hq : 0 < q) (hs : s ≤ q)
    (m : ℝ) (hm : 0 ≤ m) :
    (((2*q).choose s : ℕ) : ℝ) * Real.exp (-m*((s : ℝ)/q - (s : ℝ)^2/(2*(q : ℝ)^2))) ≤
     ((2*(q : ℝ))*Real.exp (-(39/40 : ℝ)*m/q))^s + (2 : ℝ)^(2*q)*Real.exp (-m/40) := by
  let x : ℝ := (s : ℝ)/q
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsq : (s : ℝ) ≤ q := by exact_mod_cast hs
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hq'.le
  have hx1 : x ≤ 1 := (div_le_one₀ hq').2 hsq
  have hdx : (s : ℝ)/q - (s : ℝ)^2/(2*(q : ℝ)^2) = x-x^2/2 := by
    dsimp [x]
    ring
  rw [hdx]
  by_cases h : x ≤ (1/20 : ℝ)
  · have hc : (39/40 : ℝ)*x ≤ x-x^2/2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h hx0]
    have he := mul_le_mul_of_nonpos_left hc (neg_nonpos.2 hm)
    have hchoose : (((2*q).choose s : ℕ) : ℝ) ≤ (2*(q : ℝ))^s := by
      exact_mod_cast Nat.choose_le_pow (2*q) s
    calc
      _ ≤ (2*(q : ℝ))^s * Real.exp (-m*((39/40 : ℝ)*x)) :=
        mul_le_mul hchoose (Real.exp_le_exp.2 he) (by positivity) (by positivity)
      _ = ((2*(q : ℝ))*Real.exp (-(39/40 : ℝ)*m/q))^s := by
        conv_rhs => rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        dsimp [x]
        ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hc : (1/40 : ℝ) ≤ x-x^2/2 := by
      nlinarith only [lt_of_not_ge h, mul_le_mul_of_nonneg_left hx1 hx0]
    have he : -m*(x-x^2/2) ≤ -m/40 := by
      simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonpos_left hc (neg_nonpos.2 hm)
    have hchoose : (((2*q).choose s : ℕ) : ℝ) ≤ (2:ℝ)^(2*q) := by
      exact_mod_cast Nat.choose_le_two_pow (2*q) s
    calc
      _ ≤ (2 : ℝ)^(2*q)*Real.exp (-m/40) :=
        mul_le_mul hchoose (Real.exp_le_exp.2 he) (by positivity) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
private theorem geometric_no_zero (q : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑ s : Fin q, r^(s.val+1)) ≤ r/(1-r) := by
  rw [show (∑ s : Fin q, r^(s.val+1)) = ∑ s ∈ Finset.range q, r^(s+1) from
    Fin.sum_univ_eq_sum_range (fun s : ℕ => r^(s+1)) q]
  have h : (∑ s ∈ Finset.range q, r^s) ≤ 1/(1-r) := by
    apply (le_div_iff₀ (by linarith : 0 < 1-r)).2
    rw [geom_sum_mul_neg]
    have hp : 0 ≤ r^q := pow_nonneg hr0 _
    linarith
  simp only [pow_succ, ← Finset.sum_mul]
  calc
    _ ≤ (1/(1-r))*r := mul_le_mul_of_nonneg_right h hr0
    _ = _ := by ring
theorem disconnected_probability_geometric {D T : Type} [Fintype D] [DecidableEq D] [Fintype T]
    [Fintype {f : T → D × D // ¬ Connected f}] (hq : 0 < Fintype.card D)
    (r : ℝ) (hr : r = (2*(Fintype.card D : ℝ))*Real.exp (-(39/40 : ℝ)*Fintype.card T/Fintype.card D))
    (hr1 : r < 1) :
    (Fintype.card {f : T → D × D // ¬ Connected f} : ℝ) /
      ((Fintype.card D : ℝ)^2)^(Fintype.card T) ≤
       r/(1-r) + (Fintype.card D : ℝ)*(2:ℝ)^(2*Fintype.card D)*Real.exp (-(Fintype.card T : ℝ)/40) := by
  classical
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  apply (disconnected_probability_cut_sum (D := D) (T := T) hq).trans
  let A : ℝ := (2:ℝ)^(2*Fintype.card D)*Real.exp (-(Fintype.card T : ℝ)/40)
  calc
    _ ≤ ∑ s : Fin (Fintype.card D), (r^(s.val+1) + A) := by
      apply Finset.sum_le_sum
      intro s _
      rw [hr]
      exact cut_term_split _ _ hq (Nat.succ_le_of_lt s.isLt) _ (by positivity)
    _ = (∑ s : Fin (Fintype.card D), r^(s.val+1)) + (Fintype.card D : ℝ)*A := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    _ ≤ _ := by
      have hg := geometric_no_zero (Fintype.card D) r hr0 hr1
      simpa [A, mul_assoc] using add_le_add_left hg ((Fintype.card D : ℝ)*A)
end MO357489.PivotGraph
namespace MO357489.PivotGraph
theorem geometric_central_collar (q m : ℕ) (hq : 0 < q)
    (hloge : (500 : ℝ) ≤ Real.log q)
    (hm : (67/50 : ℝ)*(q : ℝ)*Real.log q ≤ (m : ℝ)) :
    let r : ℝ := (2*(q : ℝ))*Real.exp (-(39/40 : ℝ)*m/q)
    r < 1 ∧ r/(1-r) + (q : ℝ)*(2:ℝ)^(2*q)*Real.exp (-(m : ℝ)/40) ≤
      Real.exp (-(3/10 : ℝ)*Real.log q) := by
  dsimp only
  let r : ℝ := (2*(q : ℝ))*Real.exp (-(39/40 : ℝ)*m/q)
  let E : ℝ := Real.exp (-(3/10 : ℝ)*Real.log q)
  let H : ℝ := (q : ℝ)*(2:ℝ)^(2*q)*Real.exp (-(m : ℝ)/40)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hlq := Real.log_le_sub_one_of_pos hq'
  have hmq : (67/50 : ℝ)*Real.log q ≤ (m : ℝ)/q := by
    apply (le_div_iff₀ hq').2
    nlinarith only [hm]
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hloge])
  have hr4 : r*4 ≤ E := by
    have hη : 3*Real.log 2 + Real.log q - (39/40 : ℝ)*m/q ≤ -(3/10 : ℝ)*Real.log q := by
      rw [mul_div_assoc]
      linarith only [hl2, hmq, hloge]
    have he : Real.exp (3*Real.log 2) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    have heq : r*4 = Real.exp (3*Real.log 2 + Real.log q - (39/40 : ℝ)*m/q) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, he, Real.exp_log hq']
      dsimp [r]
      rw [← neg_div]
      ring
    rw [heq]
    exact Real.exp_le_exp.2 hη
  have hrhalf : r ≤ 1/2 := by linarith only [hr4, hE1]
  have hr1 : r < 1 := by linarith
  have hrsmall : r/(1-r) ≤ E/2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-r)).2
    nlinarith only [hr4, mul_nonneg (Real.exp_pos (-(3/10 : ℝ)*Real.log q)).le (sub_nonneg.mpr hrhalf)]
  have hH2 : H*2 ≤ E := by
    have hm40 : (670/40 : ℝ)*(q : ℝ) ≤ (m : ℝ)/40 := by
      nlinarith only [hm, mul_le_mul_of_nonneg_left hloge hq'.le]
    have hpow2 : (2:ℝ)^(2*q) = Real.exp (2*(q : ℝ)*Real.log 2) := by
      calc
        _ = Real.exp (((2*q : ℕ) : ℝ)*Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (show (0:ℝ) < 2 by norm_num)]
        _ = _ := by push_cast; rfl
    have heq : H*2 = Real.exp (Real.log q + 2*(q : ℝ)*Real.log 2 - (m : ℝ)/40 + Real.log 2) := by
      rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hq',
        Real.exp_log (show (0:ℝ) < 2 by norm_num), ← hpow2]
      dsimp [H]
      rw [← neg_div]
    rw [heq]
    apply Real.exp_le_exp.2
    have hqlog := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 2*(q : ℝ) by positivity)
    nlinarith only [hl2, hlq, hm40, hqlog, hq']
  exact ⟨hr1, by linarith only [hrsmall, hH2]⟩
theorem disconnected_probability_central {D T : Type} [Fintype D] [DecidableEq D] [Fintype T]
    [Fintype {f : T → D × D // ¬ Connected f}] (hq : 0 < Fintype.card D)
    (hloge : (500 : ℝ) ≤ Real.log (Fintype.card D : ℝ))
    (hm : (67/50 : ℝ)*(Fintype.card D : ℝ)*Real.log (Fintype.card D : ℝ) ≤ (Fintype.card T : ℝ)) :
    (Fintype.card {f : T → D × D // ¬ Connected f} : ℝ) /
      ((Fintype.card D : ℝ)^2)^(Fintype.card T) ≤
        Real.exp (-(3/10 : ℝ)*Real.log (Fintype.card D : ℝ)) := by
  have h := geometric_central_collar (Fintype.card D) (Fintype.card T) hq hloge hm
  exact (disconnected_probability_geometric hq _ rfl h.1).trans h.2
end MO357489.PivotGraph
namespace MO357489.PivotGraph
theorem edge_collar_of_bounded_lines (a q m : ℕ)
    (hq : 0 < q) (hlog : (500 : ℝ) ≤ Real.log (q : ℝ))
    (ha : (9/5 : ℝ)*(q : ℝ)*Real.log (q : ℝ) ≤ (a : ℝ))
    (hm : (3/4 : ℝ)*(a : ℝ)-816 ≤ (m : ℝ)) :
    (67/50 : ℝ)*(q : ℝ)*Real.log (q : ℝ) ≤ (m : ℝ) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hl := Real.log_le_sub_one_of_pos hq'
  have hb := mul_le_mul_of_nonneg_left hlog hq'.le
  nlinarith only [ha, hm, hlog, hl, hb]
end MO357489.PivotGraph
namespace MO357489.PivotGraph
open scoped BigOperators
theorem fixed_bad_sites_count {P X : Type} [Fintype P] [DecidableEq P] [Fintype X]
    (bad : X → Prop) [Fintype {x // bad x}]
    (S : Finset P) [Fintype {f : P → X // ∀ p ∈ S, bad (f p)}] :
    Fintype.card {f : P → X // ∀ p ∈ S, bad (f p)} =
      Fintype.card {x // bad x}^S.card * Fintype.card X^(Fintype.card P-S.card) := by
  classical
  let E : {f : P → X // ∀ p ∈ S, bad (f p)} ≃
    ((S → {x // bad x}) × ((↥(Sᶜ : Finset P)) → X)) :=
    { toFun := fun f => (fun p => ⟨f.val p.val, f.property p.val p.property⟩,
      fun p => f.val p.val)
      invFun := fun g => ⟨fun p => if h : p ∈ S then (g.1 ⟨p,h⟩).val else
        g.2 ⟨p, Finset.mem_compl.2 h⟩, by
          intro p hp
          dsimp
          rw [dif_pos hp]
          exact (g.1 ⟨p,hp⟩).property⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext p
        by_cases hp : p ∈ S <;> simp [hp]
      right_inv := by
        intro g
        apply Prod.ext
        · funext p; apply Subtype.ext; simp [p.property]
        · funext p; have hp := Finset.mem_compl.1 p.property; simp [hp] }
  rw [Fintype.card_congr E, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, Finset.card_compl]
abbrev BadWitness (P : Type) [Fintype P] [DecidableEq P] (k : ℕ) :=
  ↥((Finset.univ : Finset P).powersetCard k)
abbrev ManyBad (P X : Type) [Fintype P] [DecidableEq P] (bad : X → Prop) (k : ℕ) :=
  {f : P → X // ∃ S : BadWitness P k, ∀ p ∈ S.val, bad (f p)}
theorem independent_bad_sites_count {P X : Type} [Fintype P] [DecidableEq P] [Fintype X]
    (bad : X → Prop) [Fintype {x // bad x}]
    (k : ℕ) [Fintype (ManyBad P X bad k)] :
    Fintype.card (ManyBad P X bad k) ≤
      (Fintype.card P).choose k *
        (Fintype.card {x // bad x}^k * Fintype.card X^(Fintype.card P-k)) := by
  classical
  let (S : BadWitness P k) : Fintype {f : P → X // ∀ p ∈ S.val, bad (f p)} := Fintype.ofFinite _
  apply (card_union_le (fun (S : BadWitness P k) (f : P → X) => ∀ p ∈ S.val, bad (f p))).trans
  have hS (S : BadWitness P k) : S.val.card = k := (Finset.mem_powersetCard.1 S.property).2
  simp_rw [fixed_bad_sites_count, hS]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]
  simp
theorem independent_bad_sites_fraction {P X : Type} [Fintype P] [DecidableEq P] [Fintype X]
    (bad : X → Prop) [Fintype {x // bad x}]
    (k : ℕ) [Fintype (ManyBad P X bad k)]
    (hX : 0 < Fintype.card X) (hk : k ≤ Fintype.card P) :
    (Fintype.card (ManyBad P X bad k) : ℝ)/(Fintype.card X : ℝ)^(Fintype.card P) ≤
      (2 : ℝ)^(Fintype.card P)*((Fintype.card {x // bad x} : ℝ)/(Fintype.card X : ℝ))^k := by
  let B := (Fintype.card {x // bad x} : ℝ)
  let Q := (Fintype.card X : ℝ)
  let a := Fintype.card P
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hX
  have hcount : (Fintype.card (ManyBad P X bad k) : ℝ) ≤ ((a.choose k : ℕ) : ℝ)*(B^k*Q^(a-k)) := by
    dsimp [a,B,Q]
    exact_mod_cast independent_bad_sites_count bad k
  have he : ((a.choose k : ℕ) : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast Nat.choose_le_two_pow a k
  apply (div_le_iff₀ (pow_pos hQ a)).2
  calc
    _ ≤ ((a.choose k : ℕ) : ℝ)*(B^k*Q^(a-k)) := hcount
    _ ≤ (2 : ℝ)^a*(B^k*Q^(a-k)) := mul_le_mul_of_nonneg_right he (by dsimp [B,Q]; positivity)
    _ = (2 : ℝ)^a*(B/Q)^k*Q^a := by
      have hqpow : Q^a = Q^k*Q^(a-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      rw [div_pow, hqpow]
      field_simp
end MO357489.PivotGraph
namespace MO357489.PivotGraph
open scoped BigOperators
theorem independent_bad_sites_exp {P X : Type} [Fintype P] [DecidableEq P] [Fintype X]
    (bad : X → Prop) [Fintype {x // bad x}]
    (k : ℕ) [Fintype (ManyBad P X bad k)]
    (hX : 0 < Fintype.card X) (hk : k ≤ Fintype.card P) (d : ℝ)
    (hd : (Fintype.card {x // bad x} : ℝ)/(Fintype.card X : ℝ) ≤ Real.exp d) :
    (Fintype.card (ManyBad P X bad k) : ℝ)/(Fintype.card X : ℝ)^(Fintype.card P) ≤
      Real.exp ((Fintype.card P : ℝ)*Real.log 2 + (k : ℝ)*d) := by
  apply (independent_bad_sites_fraction bad k hX hk).trans
  have he : ((Fintype.card {x // bad x} : ℝ)/(Fintype.card X : ℝ))^k ≤ (Real.exp d)^k :=
    pow_le_pow_left₀ (by positivity) hd _
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2^(Fintype.card P))).trans
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
theorem many_bad_pivots_exp {D T P : Type} [Fintype D] [DecidableEq D] [Fintype T]
    [Fintype P] [DecidableEq P] [DecidableEq T]
    [Fintype {f : T → D × D // ¬ Connected f}]
    (k : ℕ) [Fintype (ManyBad P (T → D × D) (fun f => ¬ Connected f) k)]
    (hk : k ≤ Fintype.card P) (hq : 0 < Fintype.card D)
    (hloge : (500 : ℝ) ≤ Real.log (Fintype.card D : ℝ))
    (hm : (67/50 : ℝ)*(Fintype.card D : ℝ)*Real.log (Fintype.card D : ℝ) ≤ (Fintype.card T : ℝ)) :
    (Fintype.card (ManyBad P (T → D × D) (fun f => ¬ Connected f) k) : ℝ)/
      ((Fintype.card D : ℝ)^2)^(Fintype.card T * Fintype.card P) ≤
      Real.exp ((Fintype.card P : ℝ)*Real.log 2 - (3/10 : ℝ)*(k : ℝ)*Real.log (Fintype.card D : ℝ)) := by
  have hcard : Fintype.card (T → D × D) =
      ((Fintype.card D)^2)^(Fintype.card T) := by
    rw [Fintype.card_fun, Fintype.card_prod, pow_two]
  have hcardR : (Fintype.card (T → D × D) : ℝ) =
      ((Fintype.card D : ℝ)^2)^(Fintype.card T) := by exact_mod_cast hcard
  have hX : 0 < Fintype.card (T → D × D) := by rw [hcard]; positivity
  have hb := disconnected_probability_central (D := D) (T := T) hq hloge hm
  have hd : (Fintype.card {f : T → D × D // ¬ Connected f} : ℝ)/(Fintype.card (T → D × D) : ℝ) ≤
      Real.exp (-(3/10 : ℝ)*Real.log (Fintype.card D : ℝ)) := by rw [hcardR]; exact hb
  have h := independent_bad_sites_exp (P := P) (fun (f : T → D × D) => ¬ Connected f)
    k hX hk (-(3/10 : ℝ)*Real.log (Fintype.card D : ℝ)) hd
  rw [hcardR, ← pow_mul] at h
  convert h using 1
  congr 1
  ring
end MO357489.PivotGraph
namespace MO357489.PivotGraph
def corePivotEquiv (I P D : Type) : (((I × P) ⊕ (P × I)) → D) ≃ (P → I → D × D) where
  toFun f p i := (f (.inl (i,p)), f (.inr (p,i)))
  invFun g v := match v with
    | .inl (i,p) => (g p i).1
    | .inr (p,i) => (g p i).2
  left_inv f := by funext v; cases v <;> rfl
  right_inv g := by funext p i; rfl
theorem atLeastBad_has_witness {P X : Type} [Fintype P] [DecidableEq P]
    (f : P → X) (bad : X → Prop) [DecidablePred bad] (k : ℕ)
    (h : k ≤ (Finset.univ.filter (fun p => bad (f p))).card) :
    ∃ S : BadWitness P k, ∀ p ∈ S.val, bad (f p) := by
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq h
  have ht' : t ∈ (Finset.univ : Finset P).powersetCard k := by simp [Finset.mem_powersetCard, hcard]
  exact ⟨⟨t,ht'⟩, fun p hp => (Finset.mem_filter.1 (ht hp)).2⟩
end MO357489.PivotGraph
namespace MO357489.PivotGraph
abbrev BoundedCore (I P D : Type) := (((I × P) ⊕ (P × I)) → D)
abbrev BadCore (I P D : Type) [Fintype P] [DecidableEq P] (k : ℕ) :=
  {g : BoundedCore I P D // ∃ S : BadWitness P k,
    ∀ p ∈ S.val, ¬ Connected (corePivotEquiv I P D g p)}
theorem many_bad_core_exp {D T P : Type} [Fintype D] [DecidableEq D] [Fintype T]
    [Fintype P] [DecidableEq P] [DecidableEq T]
    [Fintype {f : T → D × D // ¬ Connected f}]
    (k : ℕ) [hBadCore : Fintype (BadCore T P D k)]
    (hk : k ≤ Fintype.card P) (hq : 0 < Fintype.card D)
    (hloge : (500 : ℝ) ≤ Real.log (Fintype.card D : ℝ))
    (hm : (67/50 : ℝ)*(Fintype.card D : ℝ)*Real.log (Fintype.card D : ℝ) ≤ (Fintype.card T : ℝ)) :
    (Fintype.card (BadCore T P D k) : ℝ)/
      ((Fintype.card D : ℝ)^2)^(Fintype.card T * Fintype.card P) ≤
      Real.exp ((Fintype.card P : ℝ)*Real.log 2 - (3/10 : ℝ)*(k : ℝ)*Real.log (Fintype.card D : ℝ)) := by
  classical
  let E := corePivotEquiv T P D
  let M := ManyBad P (T → D × D) (fun f => ¬ Connected f) k
  let : Fintype M := Fintype.ofFinite _
  let F : BadCore T P D k ≃ M :=
    { toFun g := ⟨E g.val, g.property⟩
      invFun f := ⟨E.symm f.val, by
          change ∃ s : BadWitness P k, ∀ p ∈ s.val, ¬Connected (E (E.symm f.val) p)
          simpa only [Equiv.apply_symm_apply] using f.property⟩
      left_inv g := Subtype.ext (E.symm_apply_apply g.val)
      right_inv f := Subtype.ext (E.apply_symm_apply f.val) }
  rw [Fintype.card_congr F]
  exact many_bad_pivots_exp k hk hq hloge hm
end MO357489.PivotGraph
namespace MO357489.FreeCore
abbrev FullCore {G : Type} [DecidableEq G] (q : ℕ) (W : Finset G) :=
  ∀ i : G × G, Cell q W i
theorem core_card_pos {G : Type} [Fintype G] [DecidableEq G]
    (q : ℕ) (W : Finset G) (hq : 0 < q) : 0 < Fintype.card (FullCore q W) := by
  rw [Fintype.card_pi]
  apply Finset.prod_pos
  intro i _
  simp only [Cell, Fintype.card_fin]
  omega
theorem card_cross {G : Type} [DecidableEq G] (I P : Finset G) :
    Fintype.card (Cross I P) = 2*Fintype.card (↥I)*Fintype.card (↥P) := by
  dsimp [Cross]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Nat.mul_comm (Fintype.card (↥P)) (Fintype.card (↥I)), ← two_mul, mul_assoc]
def fullPivotBad {G : Type} [DecidableEq G] (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W) (q k : ℕ)
    (f : FullCore q W) : Prop :=
  ∃ S : PivotGraph.BadWitness (↥P) k, ∀ p ∈ S.val,
    ¬ PivotGraph.Connected (PivotGraph.corePivotEquiv (↥I) (↥P) (Fin q)
      (crossRead q I P W hIP hIW hPW f) p)
def fullRectangleBad {G : Type} [DecidableEq G] (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W) (q j k : ℕ)
    (f : FullCore q W) : Prop :=
  ∃ w : PivotWitness (↥I) (↥P) (Fin q) j k,
    ∀ x, pivotRect w x → crossRead q I P W hIP hIW hPW f x ≠ w.2.2
theorem full_pivot_bad_probability {G : Type} [Fintype G] [DecidableEq G]
    (I P W : Finset G) (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (q k : ℕ) [hF : Fintype {f : FullCore q W // fullPivotBad I P W hIP hIW hPW q k f}]
    (hk : k ≤ Fintype.card (↥P)) (hq : 0 < q)
    (hloge : (500 : ℝ) ≤ Real.log (q : ℝ))
    (hm : (67/50 : ℝ)*(q : ℝ)*Real.log (q : ℝ) ≤ (Fintype.card (↥I) : ℝ)) :
    (Fintype.card {f : FullCore q W // fullPivotBad I P W hIP hIW hPW q k f} : ℝ) /
      (Fintype.card (FullCore q W) : ℝ) ≤
      Real.exp ((Fintype.card (↥P) : ℝ)*Real.log 2 - (3/10 : ℝ)*(k : ℝ)*Real.log (q : ℝ)) := by
  classical
  let bad (g : Cross I P → Fin q) := ∃ S : PivotGraph.BadWitness (↥P) k, ∀ p ∈ S.val,
    ¬ PivotGraph.Connected (PivotGraph.corePivotEquiv (↥I) (↥P) (Fin q) g p)
  let hbType : Fintype {g : Cross I P → Fin q // bad g} := Fintype.ofFinite _
  let : Fintype {f : (↥I) → Fin q × Fin q // ¬ PivotGraph.Connected f} := Fintype.ofFinite _
  have hp (i : G × G) : 0 < Fintype.card (Cell q W i) := by simp only [Cell, Fintype.card_fin]; omega
  have hEq := embedded_projection_probability (Cell q W) (crossEmb I P hIP)
    (crossPalette q I P W hIP hIW hPW) hp bad (hB := hbType) (hLift := hF)
  apply hEq.trans_le
  rw [Fintype.card_fun, card_cross, Fintype.card_fin]
  push_cast
  rw [mul_assoc 2, pow_mul]
  have hb := PivotGraph.many_bad_core_exp (D := Fin q) (T := (↥I)) (P := (↥P)) k (hBadCore := hbType) hk
    (by simpa only [Fintype.card_fin] using hq)
    (by simpa only [Fintype.card_fin] using hloge)
    (by simpa only [Fintype.card_fin] using hm)
  simpa only [Fintype.card_fin] using hb
theorem full_rectangle_bad_probability {G : Type} [Fintype G] [DecidableEq G]
    (I P W : Finset G) (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (q j k : ℕ) [hF : Fintype {f : FullCore q W // fullRectangleBad I P W hIP hIW hPW q j k f}]
    (hq : 0 < q) (hn : j*k ≤ 2*Fintype.card (↥I)*Fintype.card (↥P)) :
    (Fintype.card {f : FullCore q W // fullRectangleBad I P W hIP hIW hPW q j k f} : ℝ) /
      (Fintype.card (FullCore q W) : ℝ) ≤
      2^(Fintype.card (↥I)+Fintype.card (↥P)) * 2 * (q : ℝ) * Real.exp (-(j*k : ℝ)/q) := by
  classical
  let bad (g : Cross I P → Fin q) := ∃ w : PivotWitness (↥I) (↥P) (Fin q) j k,
    ∀ x, pivotRect w x → g x ≠ w.2.2
  let hbType : Fintype {g : Cross I P → Fin q // bad g} := Fintype.ofFinite _
  have hp (i : G × G) : 0 < Fintype.card (Cell q W i) := by simp only [Cell, Fintype.card_fin]; omega
  have hEq := embedded_projection_probability (Cell q W) (crossEmb I P hIP)
    (crossPalette q I P W hIP hIW hPW) hp bad (hB := hbType) (hLift := hF)
  apply hEq.trans_le
  rw [Fintype.card_fun, card_cross, Fintype.card_fin]
  push_cast
  have hb := pivot_rectangle_relative_exp (I := (↥I)) (P := (↥P)) (C := Fin q) j k (hPivotBad := hbType)
    (by simpa only [Fintype.card_fin] using Nat.succ_le_of_lt hq) hn
  simpa only [Fintype.card_fin] using hb
end MO357489.FreeCore
namespace MO357489.FreeCore
theorem union_two_ratio {X : Type} [Fintype X] (p r : X → Prop)
    [hLeft : Fintype {x // p x}] [hRight : Fintype {x // r x}] [hUnion : Fintype {x // p x ∨ r x}]
    (hp : 0 < Fintype.card X) (B C : ℝ)
    (hb : (Fintype.card {x // p x} : ℝ)/(Fintype.card X : ℝ) ≤ B)
    (hc : (Fintype.card {x // r x} : ℝ)/(Fintype.card X : ℝ) ≤ C) :
    (Fintype.card {x // p x ∨ r x} : ℝ)/(Fintype.card X : ℝ) ≤ B+C := by
  classical
  let g : {x // p x ∨ r x} → ({x // p x} ⊕ {x // r x}) :=
    fun x => if h : p x.val then .inl ⟨x.val,h⟩ else .inr ⟨x.val, x.property.resolve_left h⟩
  let read : ({x // p x} ⊕ {x // r x}) → X :=
    Sum.elim (fun v => v.val) (fun v => v.val)
  have hgval (x : {x // p x ∨ r x}) : read (g x) = x.val := by
    dsimp [g]
    split <;> rfl
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    have he := congrArg read h
    simpa only [hgval] using he
  have hn := Fintype.card_le_of_injective g hg
  rw [Fintype.card_sum] at hn
  have hf : (Fintype.card {x // p x ∨ r x} : ℝ) ≤
      (Fintype.card {x // p x} : ℝ)+(Fintype.card {x // r x} : ℝ) := by exact_mod_cast hn
  have hp' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hp
  exact (div_le_div_of_nonneg_right hf hp'.le).trans <|
    by rw [add_div]; exact add_le_add hb hc
def MarkEvent {G : Type} [Fintype G] [DecidableEq G] (q : ℕ) (W : Finset G) (k : ℕ)
    (f : FullCore q W) : Prop :=
  ∃ w : LineWitness G Unit k, ∀ i ∈ w.2.val.map (lineEmb w.1.1), marked q W i (f i)
def ConcEvent {G : Type} [Fintype G] [DecidableEq G] (q : ℕ) (W : Finset G) (k : ℕ)
    (f : FullCore q W) : Prop :=
  ∃ w : LineWitness G (Fin q ⊕ G) k, ∀ i ∈ w.2.val.map (lineEmb w.1.1), value q W i (f i) = w.1.2
def GenericBad {G : Type} [Fintype G] [DecidableEq G] (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (q kp j k km kc : ℕ) (f : FullCore q W) : Prop :=
  (fullPivotBad I P W hIP hIW hPW q kp f ∨ fullRectangleBad I P W hIP hIW hPW q j k f) ∨
    (MarkEvent q W km f ∨ ConcEvent q W kc f)
theorem full_core_bad_probability {G : Type} [Fintype G] [DecidableEq G]
    (I P W : Finset G) (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (q kp j k km kc : ℕ)
    [hFinal : Fintype {f : FullCore q W // GenericBad I P W hIP hIW hPW q kp j k km kc f}]
    (hq : 0 < q) (hkp : kp ≤ Fintype.card (↥P))
    (hloge : (500 : ℝ) ≤ Real.log (q : ℝ))
    (hm : (67/50 : ℝ)*(q : ℝ)*Real.log (q : ℝ) ≤ (Fintype.card (↥I) : ℝ))
    (hn : j*k ≤ 2*Fintype.card (↥I)*Fintype.card (↥P)) :
    (Fintype.card {f : FullCore q W // GenericBad I P W hIP hIW hPW q kp j k km kc f} : ℝ) /
      (Fintype.card (FullCore q W) : ℝ) ≤
      (Real.exp ((Fintype.card (↥P) : ℝ)*Real.log 2 - (3/10 : ℝ)*(kp : ℝ)*Real.log (q : ℝ)) +
       2^(Fintype.card (↥I)+Fintype.card (↥P)) * 2 * (q : ℝ) * Real.exp (-(j*k : ℝ)/q)) +
      ((2*(Fintype.card G : ℝ)*2^(Fintype.card G))*(2/(q : ℝ))^km +
       (2*(Fintype.card G : ℝ)*((q : ℝ)+Fintype.card G)*2^(Fintype.card G))*(2/(q : ℝ))^kc) := by
  classical
  let A := FullCore q W
  let pp : A → Prop := fullPivotBad I P W hIP hIW hPW q kp
  let rr : A → Prop := fullRectangleBad I P W hIP hIW hPW q j k
  let mm : A → Prop := MarkEvent q W km
  let cc : A → Prop := ConcEvent q W kc
  let instP : Fintype {f : A // pp f} := Fintype.ofFinite _
  let instR : Fintype {f : A // rr f} := Fintype.ofFinite _
  let instM : Fintype {f : A // mm f} := Fintype.ofFinite _
  let instC : Fintype {f : A // cc f} := Fintype.ofFinite _
  let instPR : Fintype {f : A // pp f ∨ rr f} := Fintype.ofFinite _
  let instMC : Fintype {f : A // mm f ∨ cc f} := Fintype.ofFinite _
  have hA := core_card_pos q W hq
  have h₁ := full_pivot_bad_probability I P W hIP hIW hPW q kp (hF := instP) hkp hq hloge hm
  have h₂ := full_rectangle_bad_probability I P W hIP hIW hPW q j k (hF := instR) hq hn
  have h₃ := @marked_lines_probability G _ _ q W km instM hq
  have h₄ := @concentrated_lines_probability G _ _ q W kc instC hq
  exact union_two_ratio _ _ (hLeft := instPR) (hRight := instMC) (hUnion := hFinal) hA _ _
    (union_two_ratio pp rr (hLeft := instP) (hRight := instR) (hUnion := instPR) hA _ _ h₁ h₂)
    (union_two_ratio mm cc (hLeft := instM) (hRight := instC) (hUnion := instMC) hA _ _ h₃ h₄)
end MO357489.FreeCore
namespace MO357489.FreeCore
open scoped BigOperators
def eligibleSet {G : Type} [Fintype G] [DecidableEq G] (W : Finset G) : Finset (G × G) :=
  Finset.univ.filter (fun i => eligible W i = true)
theorem eligible_card_le {G : Type} [Fintype G] [DecidableEq G] (W : Finset G) :
    (eligibleSet W).card ≤ 2*Fintype.card G*W.card + Fintype.card G := by
  let diagE : G ↪ G × G := ⟨fun x => (x,x), fun _ _ h => congrArg Prod.fst h⟩
  let diag := (Finset.univ : Finset G).map diagE
  let L := W ×ˢ (Finset.univ : Finset G)
  let R := (Finset.univ : Finset G) ×ˢ W
  have he : eligibleSet W ⊆ (L ∪ R) ∪ diag := by
    intro z hz
    have hh : z.1 ∈ W ∨ z.2 ∈ W ∨ z.1 = z.2 := by
      simpa [eligibleSet, eligible] using hz
    rcases hh with h | h | h
    · simp [L, h]
    · simp [R, h]
    · apply Finset.mem_union_right
      exact Finset.mem_map.2 ⟨z.1,Finset.mem_univ _,Prod.ext rfl h⟩
  calc
    _ ≤ ((L∪R)∪diag).card := Finset.card_le_card he
    _ ≤ L.card+R.card+diag.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ = _ := by
      simp only [L,R,diag,Finset.card_product,Finset.card_map,Finset.card_univ,two_mul,Nat.add_mul]
      rw [Nat.mul_comm W.card (Fintype.card G)]
theorem full_core_card_exact {G : Type} [Fintype G] [DecidableEq G] (q : ℕ) (W : Finset G) :
    Fintype.card (FullCore q W) =
      (q+2)^(eligibleSet W).card * q^(Fintype.card G*Fintype.card G-(eligibleSet W).card) := by
  rw [Fintype.card_pi]
  simp only [Cell, Fintype.card_fin]
  have h : ∀ i : G × G, q + (if eligible W i then 2 else 0) =
      if eligible W i = true then q+2 else q := by
    intro i; by_cases h : eligible W i = true <;> simp [h]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have he : (Finset.univ.filter (fun i : G × G => ¬eligible W i = true)).card =
      Fintype.card G*Fintype.card G-(eligibleSet W).card := by
    have hc : (eligibleSet W)ᶜ = Finset.univ.filter (fun i : G × G => ¬eligible W i = true) := by
      ext i; simp [eligibleSet]
    rw [←hc, Finset.card_compl, Fintype.card_prod]
  rw [he]
  rfl
theorem unmarked_core_card_exact {G : Type} [Fintype G] [DecidableEq G] (q : ℕ) (W : Finset G)
    [Fintype {f : FullCore q W // ∀ i, ¬marked q W i (f i)}] :
    Fintype.card {f : FullCore q W // ∀ i, ¬marked q W i (f i)} =
      q^(Fintype.card G*Fintype.card G) := by
  let E : {f : FullCore q W // ∀ i, ¬marked q W i (f i)} ≃ ((G × G) → Fin q) :=
    { toFun f i := ⟨(f.val i).val, Nat.lt_of_not_ge (f.property i)⟩
      invFun f := ⟨fun i => ⟨(f i).val, by
        have h := (f i).isLt
        change (f i).val < q + (if eligible W i then 2 else 0)
        omega⟩, fun i => Nat.not_le_of_lt (f i).isLt⟩
      left_inv f := by rfl
      right_inv f := by rfl }
  rw [Fintype.card_congr E, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
end MO357489.FreeCore
namespace MO357489.FreeCore
open scoped BigOperators
theorem full_core_alphabet_inflation {G : Type} [Fintype G] [DecidableEq G] (q : ℕ) (W : Finset G)
    (hq : 0 < q) :
    (Fintype.card (FullCore q W) : ℝ) ≤
      (q : ℝ)^(Fintype.card G*Fintype.card G) *
      Real.exp ((4*(W.card : ℝ)+2)*(Fintype.card G : ℝ)/(q : ℝ)) := by
  let a := Fintype.card G
  let r := (eligibleSet W).card
  have hr : r ≤ a*a := by
    have h := Finset.card_le_univ (s := eligibleSet W)
    simpa only [Fintype.card_prod] using h
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdet := eligible_card_le W
  have hfactor : (q : ℝ) + 2 = (q : ℝ)*(1 + 2/(q : ℝ)) := by field_simp
  have hlin : 1 + 2/(q : ℝ) ≤ Real.exp (2/(q : ℝ)) := by
    simpa only [sub_neg_eq_add, neg_neg] using (Real.one_sub_le_exp_neg (-(2/(q : ℝ))))
  have hr' : (r : ℝ) ≤ 2*(a : ℝ)*(W.card : ℝ)+a := by
    exact_mod_cast hdet
  have hexp : (r : ℝ)*(2/(q : ℝ)) ≤ (4*(W.card : ℝ)+2)*(a : ℝ)/(q : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hr' (show 0 ≤ 2/(q : ℝ) by positivity)
    calc
      _ ≤ (2*(a : ℝ)*(W.card : ℝ)+a)*(2/(q : ℝ)) := h
      _ = _ := by ring
  rw [full_core_card_exact]
  push_cast
  change ((q : ℝ)+2)^r * (q : ℝ)^(a*a-r) ≤ _
  rw [hfactor,mul_pow,mul_right_comm,←pow_add,Nat.add_sub_of_le hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ Real.exp (2/(q : ℝ))^r := pow_le_pow_left₀ (by positivity) hlin _
    _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 hexp
end MO357489.FreeCore
namespace MO357489
namespace PivotGraph
theorem Connected.constant {D T S : Type} {f : T → D × D}
    (h : Connected f) (L R : D → S)
    (edgeEq : ∀ t, L (f t).1 = R (f t).2) (d : D) :
    (∀ x, L x = L d) ∧ (∀ x, R x = L d) := by
  let val : Vert D → S := Sum.elim L R
  have same {x y : Vert D} (p : Relation.ReflTransGen (edge f) x y) : val x = val y := by
    induction p with
    | refl => rfl
    | tail p' e ih =>
      apply ih.trans
      obtain ⟨t, he | he⟩ := e
      · rw [he.1, he.2]; exact edgeEq t
      · rw [he.2, he.1]; exact (edgeEq t).symm
  exact ⟨fun x => same (h (.inl x) (.inl d)), fun x => same (h (.inr x) (.inl d))⟩
theorem Connected.first_onto {D T : Type} {f : T → D × D}
    (h : Connected f) (d : D) : ∃ t, (f t).1 = d := by
  have path := h (.inr d) (.inl d)
  cases path with
  | tail _ he =>
    obtain ⟨t, he | he⟩ := he
    · cases he.2
    · exact ⟨t, Sum.inl.inj he.1.symm⟩
end PivotGraph
namespace FreeCore
theorem value_crossRead {G : Type} [DecidableEq G] (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W) (q : ℕ)
    (f : FullCore q W) (c : Cross I P) :
    value q W (crossEmb I P hIP c) (f (crossEmb I P hIP c)) =
      Sum.inl (crossRead q I P W hIP hIW hPW f c) := by
  have he := eligible_cross_false I P W hIP hIW hPW c
  have hlt := (f (crossEmb I P hIP c)).isLt
  change _ < q + (if eligible W (crossEmb I P hIP c) then 2 else 0) at hlt
  simp only [he, Bool.false_eq_true, if_false, Nat.add_zero] at hlt
  simp only [value, dif_pos hlt]
  congr 1
end FreeCore
end MO357489
namespace MO357489.FreeCore
theorem rectangle_cover {G : Type} [DecidableEq G] (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W) (q j k : ℕ)
    (f : FullCore q W) (h : ¬ fullRectangleBad I P W hIP hIW hPW q j k f)
    (J : Finset (↥I)) (Q : Finset (↥P)) (hJ : j ≤ J.card) (hQ : k ≤ Q.card)
    (d : Fin q) :
    (∃ b ∈ J, ∃ p ∈ Q, crossRead q I P W hIP hIW hPW f (.inl (b,p)) = d) ∧
    (∃ b ∈ J, ∃ p ∈ Q, crossRead q I P W hIP hIW hPW f (.inr (p,b)) = d) := by
  classical
  constructor <;> by_contra hfail <;> apply h
  · let w : PivotWitness (↥I) (↥P) (Fin q) j k := (⟨(J,Q), hJ,hQ⟩, false, d)
    refine ⟨w, ?_⟩
    intro c hc he
    cases c with
    | inl x => exact hfail ⟨x.1,hc.2.1,x.2,hc.2.2,he⟩
    | inr x => cases hc.1
  · let w : PivotWitness (↥I) (↥P) (Fin q) j k := (⟨(J,Q), hJ,hQ⟩, true, d)
    refine ⟨w, ?_⟩
    intro c hc he
    cases c with
    | inl x => cases hc.1
    | inr x => exact hfail ⟨x.2,hc.2.1,x.1,hc.2.2,he⟩
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem good_pivots_card {G : Type} [DecidableEq G] (I P W : Finset G)
    (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W) (q kp k : ℕ)
    (f : FullCore q W) (h : ¬ fullPivotBad I P W hIP hIW hPW q kp f)
    (hk : kp + k ≤ P.card + 1) :
    k ≤ ((Finset.univ : Finset (↥P)).filter (fun p =>
      PivotGraph.Connected (PivotGraph.corePivotEquiv (↥I) (↥P) (Fin q)
        (crossRead q I P W hIP hIW hPW f) p))).card := by
  classical
  let g := PivotGraph.corePivotEquiv (↥I) (↥P) (Fin q) (crossRead q I P W hIP hIW hPW f)
  have hn : ((Finset.univ : Finset (↥P)).filter (fun p => ¬ PivotGraph.Connected (g p))).card < kp := by
    by_contra! e
    apply h
    exact PivotGraph.atLeastBad_has_witness g (fun w => ¬ PivotGraph.Connected w) kp e
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (↥P)))
    (fun p => PivotGraph.Connected (g p))
  rw [Finset.card_univ, Fintype.card_coe] at hc
  change k ≤ (Finset.univ.filter (fun p => PivotGraph.Connected (g p))).card
  omega
end MO357489.FreeCore
namespace MO357489.FreeCore
theorem no_heavy_line {G : Type} [Fintype G] [DecidableEq G]
    {q k : ℕ} {W : Finset G} {f : FullCore q W}
    (h : ¬ MarkEvent q W k f) (l : Line G) (J : Finset G)
    (hJ : ∀ x ∈ J, marked q W (lineEmb l x) (f (lineEmb l x))) : J.card < k := by
  classical
  by_contra! hcard
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hcard
  apply h
  refine ⟨((l,()), ⟨T, by simp [Finset.mem_powersetCard,hcard]⟩), ?_⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
  exact hJ x (hT hx)
theorem no_concentrated_line {G : Type} [Fintype G] [DecidableEq G]
    {q k : ℕ} {W : Finset G} {f : FullCore q W}
    (h : ¬ ConcEvent q W k f) (l : Line G) (v : Fin q ⊕ G) (J : Finset G)
    (hJ : ∀ x ∈ J, value q W (lineEmb l x) (f (lineEmb l x)) = v) : J.card < k := by
  classical
  by_contra! hcard
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hcard
  apply h
  refine ⟨((l,v), ⟨T, by simp [Finset.mem_powersetCard,hcard]⟩), ?_⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
  exact hJ x (hT hx)
end MO357489.FreeCore
namespace MO357489.FreeCore
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem clean_line_large {G : Type} [Fintype G] [DecidableEq G]
    {q km j : ℕ} {W : Finset G} {f : FullCore q W}
    (hm : ¬ MarkEvent q W km f) (I : Finset G) (l : Line G)
    (hj : j + km ≤ I.card + 1) :
    j ≤ ((Finset.univ : Finset (↥I)).filter (fun (b : ↥I) =>
      ¬ marked q W (lineEmb l b.val) (f (lineEmb l b.val)))).card := by
  classical
  let bad (b : ↥I) := marked q W (lineEmb l b.val) (f (lineEmb l b.val))
  let T := (Finset.univ : Finset (↥I)).filter bad
  let into : (↥I) ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  have hb : T.card < km := by
    have h := no_heavy_line hm l (T.map into) (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hb).2)
    simpa using h
  have hh := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (↥I))) bad
  rw [Finset.card_univ,Fintype.card_coe] at hh
  change j ≤ (Finset.univ.filter (fun b => ¬ bad b)).card
  change _ + _ = _ at hh
  change (Finset.univ.filter bad).card < km at hb
  omega
end MO357489.FreeCore
namespace MO357489.FreeCore
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem generic_core_unmarked_mixed {G S : Type} [Fintype G] [DecidableEq G]
    (I P W : Finset G) (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (q kp j k km kc : ℕ) (f : FullCore q W)
    (hq : 0 < q) (hk : 0 < k) (hp : kp + k ≤ P.card + 1)
    (hj : j + km ≤ I.card + 1) (hc : kc + km ≤ Fintype.card G + 1)
    (hkc : 0 < kc)
    (hgood : ¬ GenericBad I P W hIP hIW hPW q kp j k km kc f)
    (ι : Fin q ⊕ G ↪ S) (m : S → S → S)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hcore : ∀ x y, m (ι (.inr x)) (ι (.inr y)) = ι (value q W (x,y) (f (x,y)))) :
    ∃ e, (∀ x d, m (ι (.inr x)) (ι (.inl d)) = e) ∧
      (∀ x d, m (ι (.inl d)) (ι (.inr x)) = e) ∧
      (∀ x y, ¬marked q W (x,y) (f (x,y))) := by
  classical
  have hP : ¬ fullPivotBad I P W hIP hIW hPW q kp f := fun h => hgood (Or.inl (Or.inl h))
  have hR : ¬ fullRectangleBad I P W hIP hIW hPW q j k f := fun h => hgood (Or.inl (Or.inr h))
  have hM : ¬ MarkEvent q W km f := fun h => hgood (Or.inr (Or.inl h))
  have hC : ¬ ConcEvent q W kc f := fun h => hgood (Or.inr (Or.inr h))
  let g (x : G) := ι (Sum.inr x)
  let d (x : Fin q) := ι (Sum.inl x)
  let c := crossRead q I P W hIP hIW hPW f
  let w := PivotGraph.corePivotEquiv (↥I) (↥P) (Fin q) c
  let Q := (Finset.univ : Finset (↥P)).filter (fun p => PivotGraph.Connected (w p))
  have hQ : k ≤ Q.card := good_pivots_card I P W hIP hIW hPW q kp k f hP hp
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (hk.trans_le hQ)
  let zero : Fin q := ⟨0,hq⟩
  let E (p : ↥P) := m (g p.val) (d zero)
  let e := m (g a.val) (d zero)
  have cbp (b : ↥I) (p : ↥P) : m (g b.val) (g p.val) = d (c (.inl (b,p))) := by
    simpa only [g,d,crossEmb,crossPoint,Function.Embedding.coeFn_mk] using
      (hcore b.val p.val).trans (congrArg ι (value_crossRead I P W hIP hIW hPW q f (.inl (b,p))))
  have cpb (b : ↥I) (p : ↥P) : m (g p.val) (g b.val) = d (c (.inr (p,b))) := by
    simpa only [g,d,crossEmb,crossPoint,Function.Embedding.coeFn_mk] using
      (hcore p.val b.val).trans (congrArg ι (value_crossRead I P W hIP hIW hPW q f (.inr (p,b))))
  have pivot (p : ↥P) (hp : p ∈ Q) :
      (∀ s, m (g p.val) (d s) = E p) ∧ (∀ s, m (d s) (g p.val) = E p) := by
    have hh : PivotGraph.Connected (w p) := (Finset.mem_filter.mp hp).2
    apply hh.constant _ _ _ zero
    intro b
    change m (g p.val) (d (c (.inl (b,p)))) = m (d (c (.inr (p,b)))) (g p.val)
    rw [← cbp, ← cpb, assoc]
  have pivotE (p : ↥P) (hp : p ∈ Q) : E p = e := by
    have hh : PivotGraph.Connected (w p) := (Finset.mem_filter.mp hp).2
    obtain ⟨b,hb⟩ := hh.first_onto zero
    change c (.inl (b,p)) = zero at hb
    calc
      E p = m (m (g a.val) (g b.val)) (g p.val) := by rw [cpb, (pivot p hp).2]
      _ = e := by rw [assoc, cbp, hb]
  have clean (l : Line G) (b : G)
      (hb : ¬ marked q W (lineEmb l b) (f (lineEmb l b))) :
      value q W (lineEmb l b) (f (lineEmb l b)) =
        Sum.inl ⟨(f (lineEmb l b)).val, Nat.lt_of_not_ge hb⟩ := by
    simp only [value, dif_pos (Nat.lt_of_not_ge hb)]
  have mixed (x : G) (s : Fin q) :
      m (g x) (d s) = e ∧ m (d s) (g x) = e := by
    constructor
    · let l : Line G := (true,x)
      let J := (Finset.univ : Finset (↥I)).filter (fun (b : ↥I) => ¬ marked q W (lineEmb l b.val) (f (lineEmb l b.val)))
      have hJ : j ≤ J.card := clean_line_large hM I l hj
      obtain ⟨b,hb,p,hp,he⟩ := (rectangle_cover I P W hIP hIW hPW q j k f hR J Q hJ hQ s).1
      have hx := congrArg ι (clean l b.val (Finset.mem_filter.mp hb).2)
      change ι (value q W (x,b.val) (f (x,b.val))) = _ at hx
      rw [← he, ← cbp, ← assoc, hcore, hx]
      exact ((pivot p hp).2 _).trans (pivotE p hp)
    · let l : Line G := (false,x)
      let J := (Finset.univ : Finset (↥I)).filter (fun (b : ↥I) => ¬ marked q W (lineEmb l b.val) (f (lineEmb l b.val)))
      have hJ : j ≤ J.card := clean_line_large hM I l hj
      obtain ⟨b,hb,p,hp,he⟩ := (rectangle_cover I P W hIP hIW hPW q j k f hR J Q hJ hQ s).2
      have hx := congrArg ι (clean l b.val (Finset.mem_filter.mp hb).2)
      change ι (value q W (b.val,x) (f (b.val,x))) = _ at hx
      rw [← he, ← cpb, assoc, hcore, hx]
      exact ((pivot p hp).1 _).trans (pivotE p hp)
  have rule (l l' : Line G) (hforces : ∀ b : G,
      ¬marked q W (lineEmb l b) (f (lineEmb l b)) →
      ι (value q W (lineEmb l' b) (f (lineEmb l' b))) = e) : False := by
    let bad (b : G) := marked q W (lineEmb l b) (f (lineEmb l b))
    let B := (Finset.univ : Finset G).filter bad
    let U := (Finset.univ : Finset G).filter (fun b => ¬ bad b)
    have hB : B.card < km := no_heavy_line hM l B (fun _ hb => (Finset.mem_filter.mp hb).2)
    have hsum : B.card + U.card = Fintype.card G := by
      exact (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) bad).trans Finset.card_univ
    have hU : kc ≤ U.card := by omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    let y := value q W (lineEmb l' b) (f (lineEmb l' b))
    have hye : ι y = e := hforces b (Finset.mem_filter.mp hb).2
    have hf := no_concentrated_line hC l' y U (by
      intro z hz
      apply ι.injective
      exact (hforces z (Finset.mem_filter.mp hz).2).trans hye.symm)
    exact (not_lt_of_ge hU) hf
  refine ⟨e, fun x s => (mixed x s).1, fun x s => (mixed x s).2, ?_⟩
  intro x y hmark
  have hnot : ¬ (f (x,y)).val < q := Nat.not_lt_of_ge hmark
  have ep : m (g x) (g y) = g x ∨ m (g x) (g y) = g y := by
    rw [hcore, value, dif_neg hnot]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ep with he | he
  · apply rule (true,y) (true,x)
    intro z hz
    have hL := congrArg ι (clean (true,y) z hz)
    change ι (value q W (y,z) (f (y,z))) = _ at hL
    change ι (value q W (x,z) (f (x,z))) = e
    simp only [g] at he
    rw [← hcore, ← he, assoc, hcore, hL]
    exact (mixed x _).1
  · apply rule (false,x) (false,y)
    intro z hz
    have hL := congrArg ι (clean (false,x) z hz)
    change ι (value q W (z,x) (f (z,x))) = _ at hL
    change ι (value q W (z,y) (f (z,y))) = e
    simp only [g] at he
    rw [← hcore, ← he, ← assoc, hcore, hL]
    exact (mixed y _).2
end MO357489.FreeCore
namespace MO357489.FreeCore
theorem generic_core_all_colors_triple_constant {G : Type} [Fintype G] [DecidableEq G]
    (I P W : Finset G) (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (q kp j k km kc : ℕ) (f : FullCore q W)
    (hq : 0 < q) (hk : 0 < k) (hp : kp + k ≤ P.card + 1)
    (hj : j + km ≤ I.card + 1) (hc : kc + km ≤ Fintype.card G + 1)
    (hkc : 0 < kc) (hg : 2 ≤ Fintype.card G)
    (hgood : ¬ GenericBad I P W hIP hIW hPW q kp j k km kc f)
    (m : (Fin q ⊕ G) → (Fin q ⊕ G) → (Fin q ⊕ G))
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hcore : ∀ x y, m (.inr x) (.inr y) = value q W (x,y) (f (x,y)))
    (hgen : GeneratesByClosure m (fun s => ∃ g, s = Sum.inr g))
    (essential : ∀ g, ¬ GeneratesByClosure m (fun s => (∃ x, s = Sum.inr x) ∧ s ≠ Sum.inr g)) :
    ∃ e, ∀ x y z, m (m x y) z = e := by
  classical
  let Gen : Fin q ⊕ G → Prop := fun s => ∃ g, s = Sum.inr g
  obtain ⟨e,hl,hr,hn⟩ := generic_core_unmarked_mixed I P W hIP hIW hPW q kp j k km kc f
    hq hk hp hj hc hkc hgood (Function.Embedding.refl _) m assoc (by simpa using hcore)
  change (∀ (x : G) (d : Fin q), m (.inr x) (.inl d) = e) at hl
  change (∀ (x : G) (d : Fin q), m (.inl d) (.inr x) = e) at hr
  have sq (x y : G) : ∃ c, m (.inr x) (.inr y) = Sum.inl c := by
    rw [hcore, value, dif_pos (Nat.lt_of_not_ge (hn x y))]
    exact ⟨_, rfl⟩
  have out (s : Fin q ⊕ G) : ¬ Gen s ↔ ∃ c, s = Sum.inl c := by
    cases s <;> simp [Gen]
  have hM : ¬ MarkEvent q W km f := fun h => hgood (Or.inr (Or.inl h))
  have hP : ¬ fullPivotBad I P W hIP hIW hPW q kp f := fun h => hgood (Or.inl (Or.inl h))
  have hR : ¬ fullRectangleBad I P W hIP hIW hPW q j k f := fun h => hgood (Or.inl (Or.inr h))
  letI : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hkm : 0 < km := by
    simpa using no_heavy_line hM (true,Classical.arbitrary G) ∅ (by simp)
  have hk' : k ≤ Fintype.card (↥P) := by
    have h := good_pivots_card I P W hIP hIW hPW q kp k f hP hp
    exact h.trans (Finset.card_le_univ _)
  have onto : ∀ b, ¬ Gen b → ∃ x y, Gen x ∧ Gen y ∧ m x y = b := by
    intro b hb
    obtain ⟨c,rfl⟩ := (out b).1 hb
    have hi' : j ≤ (Finset.univ : Finset (↥I)).card := by
      rw [Finset.card_univ,Fintype.card_coe]
      omega
    obtain ⟨i,_,p,_,hp⟩ := (rectangle_cover I P W hIP hIW hPW q j k f hR
      Finset.univ Finset.univ hi' (by simpa using hk') c).1
    refine ⟨.inr i.val,.inr p.val,⟨i.val,rfl⟩,⟨p.val,rfl⟩,?_⟩
    rw [hcore]
    exact (value_crossRead I P W hIP hIW hPW q f (.inl (i,p))).trans (congrArg Sum.inl hp)
  have he : ¬ Gen e := by
    rintro ⟨g,rfl⟩
    haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,hx⟩ := exists_ne g
    obtain ⟨b,hb⟩ := sq x x
    apply square_marker_excludes_generator_value m Gen hgen
      (by rintro s ⟨y,rfl⟩; exact essential y)
      (.inr x) (.inr g) ⟨x,rfl⟩ (fun h => hx (Sum.inr.inj h))
      (by rw [hb,hr])
    exact ⟨g,rfl⟩
  refine ⟨e, triples_eq_of_all_mixed m assoc Gen e he ?_ onto ?_ ?_⟩
  · rintro x y ⟨x,rfl⟩ ⟨y,rfl⟩
    exact (out _).2 (sq x y)
  · rintro x b ⟨x,rfl⟩ hb
    obtain ⟨c,rfl⟩ := (out b).1 hb
    exact hl x c
  · rintro x b ⟨x,rfl⟩ hb
    obtain ⟨c,rfl⟩ := (out b).1 hb
    exact hr x c
end MO357489.FreeCore
namespace MO357489.Transport
def Section3Exceptional {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (m : Op G B) : Prop :=
  (∃ h : Valid m, 12 ≤ opDefect m h) ∨
  (∃ h : Valid m, opDefect m h ≤ 11 ∧ (imagePalette m).card+3 ≤ Fintype.card B)
theorem section3_labelled_total {G B : Type} [Fintype G] [Fintype B] [Nonempty G]
    [DecidableEq G] [DecidableEq B]
    (ht : 400 ≤ Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ)) :
    (Nat.card {m : Op G B // Section3Exceptional m} : ℝ) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
        Real.exp (-2*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) +
        Real.exp (-(1/2)*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  classical
  let E := {m : Op G B // Section3Exceptional m}
  let F (m : E) : LargeOps G B ⊕ OmittedOps G B :=
    if h : ∃ vh : Valid m.val, 12 ≤ opDefect m.val vh then .inl ⟨m.val,h⟩
    else .inr ⟨m.val,m.property.resolve_left h⟩
  have hF : Function.Injective F := by
    intro m n hh
    apply Subtype.ext
    have h (m : E) : Sum.elim Subtype.val Subtype.val (F m) = m.val := by
      dsimp [F]
      split <;> rfl
    exact (h m).symm.trans ((congrArg (Sum.elim Subtype.val Subtype.val) hh).trans (h n))
  have hu := Nat.card_le_card_of_injective F hF
  rw [Nat.card_sum] at hu
  let XL := Σ u : ↥(LargeDefect.largeRankIndices (Fintype.card B)), LargeDefect.PaletteData G B u.val.1 u.val.2
  let XR := Σ q : Fin (Fintype.card B-2), Σ δ : Fin 12, LargeDefect.PaletteData G B q.val δ.val
  letI : Finite XR := by
    dsimp [XR]
    letI (q : Fin (Fintype.card B-2)) (δ : Fin 12) :
        Fintype (LargeDefect.PaletteData G B q.val δ.val) := Fintype.ofFinite _
    letI (q : Fin (Fintype.card B-2)) : Fintype (Σ δ : Fin 12, LargeDefect.PaletteData G B q.val δ.val) :=
      Sigma.instFintype
    exact Finite.of_fintype _
  have hl : Nat.card (LargeOps G B) ≤ Nat.card XL :=
    Nat.card_le_card_of_injective largeTransport.toFun (largeTransport (G := G) (B := B)).injective
  have hr : Nat.card (OmittedOps G B) ≤ Nat.card XR :=
    Nat.card_le_card_of_injective omittedTransport.toFun (omittedTransport (G := G) (B := B)).injective
  have hL : (Nat.card (LargeOps G B) : ℝ) ≤ (Nat.card XL : ℝ) := by exact_mod_cast hl
  have hR : (Nat.card (OmittedOps G B) : ℝ) ≤ (Nat.card XR : ℝ) := by exact_mod_cast hr
  let a := Fintype.card G
  let t := Fintype.card B
  let K : ℝ := (a.factorial : ℝ)*(t.factorial : ℝ)/(t:ℝ)^(a*a)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have bL := LargeDefect.large_defect_central_normalized_total (G := G) (B := B) ht hlog hlo hhi
  have bR := LargeDefect.omitted_three_central_normalized (G := G) (B := B) (by omega) hlog hlo hhi
  have h1 : (Nat.card (LargeOps G B) : ℝ)*K ≤ Real.exp (-2*(a:ℝ)*Real.log t) := by
    apply (mul_le_mul_of_nonneg_right hL hk).trans
    have he : (Nat.card XL : ℝ)*K = (Nat.card XL : ℝ)*(a.factorial : ℝ)*(t.factorial : ℝ)/(t:ℝ)^(a*a) := by
      dsimp [K]; ring
    rw [he]
    exact bL
  have h2 : (Nat.card (OmittedOps G B) : ℝ)*K ≤ Real.exp (-(1/2)*(a:ℝ)*Real.log t) := by
    apply (mul_le_mul_of_nonneg_right hR hk).trans
    have he : (Nat.card XR : ℝ)*K = (Nat.card XR : ℝ)*(a.factorial : ℝ)*(t.factorial : ℝ)/(t:ℝ)^(a*a) := by
      dsimp [K]; ring
    rw [he]
    exact bR
  have h3 : (Nat.card E : ℝ)*K ≤
    Real.exp (-2*(a:ℝ)*Real.log t) + Real.exp (-(1/2)*(a:ℝ)*Real.log t) := by
    refine (mul_le_mul_of_nonneg_right
      (show (Nat.card E : ℝ) ≤ (Nat.card (LargeOps G B) : ℝ)+(Nat.card (OmittedOps G B) : ℝ) by exact_mod_cast hu) hk).trans ?_
    rw [add_mul]
    exact add_le_add h1 h2
  have he : (Nat.card E : ℝ)*K = (Nat.card E : ℝ)*(a.factorial : ℝ)*(t.factorial : ℝ)/(t:ℝ)^(a*a) := by
    dsimp [K]; ring
  rwa [he] at h3
end MO357489.Transport
namespace MO357489.Transport
open scoped BigOperators
def tagEquiv (q : ℕ) : LargeDefect.Palette q ≃ (Fin q ⊕ Bool) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finTwoEquiv)
def decodeTag {G B : Type} {q : ℕ} (d : Fin q ↪ B) (x y : G) : Fin q ⊕ Bool → G ⊕ B
  | .inl c => .inr (d c)
  | .inr false => .inl x
  | .inr true => .inl y
theorem tagEquiv_decodes {G B : Type} {q : ℕ} (d : Fin q ↪ B) (x y : G)
    (p : LargeDefect.Palette q) :
    decodeTag d x y (tagEquiv q p) = LargeDefect.decode q d x y p := by
  obtain ⟨c,rfl⟩ := (tagEquiv q).symm.surjective p
  rw [Equiv.apply_symm_apply]
  cases c with
  | inl c =>
    have he : (tagEquiv q).symm (.inl c) = Fin.castAdd 2 c := rfl
    rw [he]
    simp [LargeDefect.decode, decodeTag]
  | inr b =>
    cases b
    · have he : (tagEquiv q).symm (.inr false) = Fin.natAdd q (0 : Fin 2) := rfl
      rw [he]
      simp [LargeDefect.decode, decodeTag]
    · have he : (tagEquiv q).symm (.inr true) = Fin.natAdd q (1 : Fin 2) := rfl
      rw [he]
      simp [LargeDefect.decode, decodeTag]
def productTagEquiv {G : Type} (q : ℕ) :
    (G → G → LargeDefect.Palette q) ≃ (G×G → Fin q ⊕ Bool) where
  toFun f i := tagEquiv q (f i.1 i.2)
  invFun f x y := (tagEquiv q).symm (f (x,y))
  left_inv f := by funext x y; exact (tagEquiv q).symm_apply_apply (f x y)
  right_inv f := by funext i; exact (tagEquiv q).apply_symm_apply (f i)
theorem lift_event_through_completion {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] {q δ : ℕ} (d : Fin q ↪ B)
    (event : (G×G → Fin q ⊕ Bool) → Prop) (hδ : δ ≤ 11) :
    Nat.card (Σ f : {f : LargeDefect.RankCore G q δ // event (productTagEquiv q f.val)},
      LargeDefect.Completion q d f.val.val) ≤
      Nat.card {f : G×G → Fin q ⊕ Bool // event f} *
        (Fintype.card G+Fintype.card B)^(12*Fintype.card B) := by
  classical
  let X := {f : LargeDefect.RankCore G q δ // event (productTagEquiv q f.val)}
  let Y := {f : G×G → Fin q ⊕ Bool // event f}
  let K (f : X) := LargeDefect.Completion q d f.val.val
  letI : Fintype X := Fintype.ofFinite _
  let F (f : X) : Y := ⟨productTagEquiv q f.val.val,f.property⟩
  have hF : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact (productTagEquiv q).injective (congrArg (fun z : Y => z.val) h)
  have hx := Nat.card_le_card_of_injective F hF
  have hf (f : X) : Nat.card (K f) ≤ (Fintype.card G+Fintype.card B)^(12*Fintype.card B) := by
    obtain ⟨R,hR,hcover⟩ := LargeDefect.exact_rank_cover q δ f.val.val f.val.property
    have h := LargeDefect.fixed_core_completion_count q d f.val.val R hcover
    have h' : Nat.card (K f) ≤ (Fintype.card G+Fintype.card B)^(R.card*Fintype.card B) := by
      letI : Fintype (K f) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact h
    have hpos : 0 < Fintype.card G+Fintype.card B := by
      obtain ⟨x,_⟩ := f.val.property.2.2
      have := Fintype.card_pos_iff.mpr (show Nonempty G from ⟨x⟩)
      omega
    exact h'.trans (Nat.pow_le_pow_right hpos (Nat.mul_le_mul_right _ (by omega)))
  letI (c : X) : Finite (K c) := by unfold K LargeDefect.Completion; infer_instance
  rw [@Nat.card_sigma _ _ _ (fun c : X => inferInstanceAs (Finite (K c)))]
  calc
    _ ≤ ∑ _ : X, (Fintype.card G+Fintype.card B)^(12*Fintype.card B) :=
      Finset.sum_le_sum (fun f _ => hf f)
    _ = Nat.card X * (Fintype.card G+Fintype.card B)^(12*Fintype.card B) := by
      rw [Nat.card_eq_fintype_card,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hx
end MO357489.Transport
namespace MO357489.Transport
open scoped BigOperators
abbrev NearQ (t : ℕ) := {q : Fin (t+1) // t ≤ q.val + 2}
abbrev NearIndex (t : ℕ) := NearQ t × Fin 12
abbrev ExceptionFamily (G B : Type) := ∀ q : ℕ, (Fin q ↪ B) → (G×G → Fin q ⊕ Bool) → Prop
def EventOps {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    (event : ExceptionFamily G B) (m : Op G B) : Prop :=
  ∃ h : Valid m, opDefect m h ≤ 11 ∧ Fintype.card B ≤ (imagePalette m).card+2 ∧
    event _ (LargeDefect.paletteEmbedding (paletteChoiceOf (imagePalette m))) (productTagEquiv _ (opCore m h))
abbrev EventAt {G B : Type} [Fintype G] (event : ExceptionFamily G B)
    (q δ : ℕ) (d : Fin q ↪ B) :=
  Σ f : {f : LargeDefect.RankCore G q δ // event q d (productTagEquiv q f.val)},
    LargeDefect.Completion q d f.val.val
abbrev EventTuples (G B : Type) [Fintype G] [Fintype B] [DecidableEq B] (event : ExceptionFamily G B) :=
  Σ I : NearIndex (Fintype.card B), Σ D : LargeDefect.PaletteChoice B I.1.val.val,
    EventAt event I.1.val.val I.2.val (LargeDefect.paletteEmbedding D)
noncomputable def eventTransport {G B : Type} [Fintype G] [Fintype B] [Nonempty G] [DecidableEq B]
    (event : ExceptionFamily G B) :
    {m : Op G B // EventOps event m} ↪ EventTuples G B event where
  toFun m := by
    let h := Classical.choose m.property
    have he := Classical.choose_spec m.property
    let q := (imagePalette m.val).card
    let δ := opDefect m.val h
    have hq : q ≤ Fintype.card B := Finset.card_le_univ _
    have hδ : δ ≤ 11 := he.1
    exact ⟨(⟨⟨q,by omega⟩,he.2.1⟩,⟨δ,by omega⟩),
      (pack m.val h).1,⟨(pack m.val h).2.1,he.2.2⟩,(pack m.val h).2.2⟩
  inj' := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : EventTuples G B event => z.2.2.2.val) h)
theorem nearQ_card (t : ℕ) : Fintype.card (NearQ t) ≤ 3 := by
  classical
  let f (q : NearQ t) : Fin 3 := ⟨t-q.val.val,by
    have := q.property
    omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Fin.ext
    have hx := x.val.isLt
    have hy := y.val.isLt
    have hh := congrArg (fun k : Fin 3 => k.val) h
    change t-x.val.val = t-y.val.val at hh
    omega
  simpa using Fintype.card_le_of_injective f hf
end MO357489.Transport
namespace MO357489.Transport
open scoped BigOperators
theorem event_ops_normalized_sum {G B : Type} [Fintype G] [Fintype B] [Nonempty G]
    [DecidableEq G] [DecidableEq B] (event : ExceptionFamily G B) (b : ℝ) (hb : 0 ≤ b)
    (uniform : ∀ q : ℕ, q ≤ Fintype.card B → Fintype.card B ≤ q+2 → ∀ d : Fin q ↪ B,
      (Nat.card {f : G×G → Fin q ⊕ Bool // event q d f} : ℝ) *
        (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
        ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
        (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤ b) :
    (Nat.card {m : Op G B // EventOps event m} : ℝ) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
        36 * (2:ℝ)^(Fintype.card B) * b := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let K : ℝ := (a.factorial : ℝ) * (t.factorial : ℝ) / (t:ℝ)^(a*a)
  let N := NearIndex t
  let P (I : N) := LargeDefect.PaletteChoice B I.1.val.val
  let V (I : N) (D : P I) := EventAt event I.1.val.val I.2.val (LargeDefect.paletteEmbedding D)
  let X (I : N) := Σ D : P I, V I D
  letI (I : N) (D : P I) : Fintype (V I D) := @Fintype.ofFinite _ (by dsimp [V]; infer_instance)
  letI (I : N) : Fintype (X I) := Sigma.instFintype
  letI : Fintype (Σ I : N, X I) := Sigma.instFintype
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hN : Fintype.card N ≤ 36 := by
    dsimp [N,NearIndex]
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right 12 (nearQ_card t)
  have hf (I : N) (D : P I) : (Nat.card (V I D) : ℝ)*K ≤ b := by
    have h1 := lift_event_through_completion (LargeDefect.paletteEmbedding D)
      (event I.1.val.val (LargeDefect.paletteEmbedding D)) (δ := I.2.val)
      (by have := I.2.isLt; omega)
    have hc : (Nat.card (V I D) : ℝ) ≤
        (Nat.card {f : G×G → Fin I.1.val.val ⊕ Bool // event I.1.val.val (LargeDefect.paletteEmbedding D) f} : ℝ)*
          ((a:ℝ)+t)^(12*t) := by exact_mod_cast h1
    refine (mul_le_mul_of_nonneg_right hc hK).trans ?_
    have hh := uniform I.1.val.val (Nat.lt_succ_iff.mp I.1.val.isLt) I.1.property
      (LargeDefect.paletteEmbedding D)
    have he : ((Nat.card {f : G×G → Fin I.1.val.val ⊕ Bool // event I.1.val.val (LargeDefect.paletteEmbedding D) f} : ℝ)*
          ((a:ℝ)+t)^(12*t))*K =
        (Nat.card {f : G×G → Fin I.1.val.val ⊕ Bool // event I.1.val.val (LargeDefect.paletteEmbedding D) f} : ℝ)*
          ((a:ℝ)+t)^(12*t)*(a.factorial : ℝ)*(t.factorial : ℝ)/(t:ℝ)^(a*a) := by dsimp [K]; ring
    rw [he]
    exact hh
  have hX (I : N) : (Nat.card (X I) : ℝ)*K ≤ (2:ℝ)^t*b := by
    rw [Nat.card_sigma,Nat.cast_sum,Finset.sum_mul]
    have hP : Fintype.card (P I) = t.choose I.1.val.val := by
      dsimp [P,LargeDefect.PaletteChoice,t]
      rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
    calc
      _ ≤ ∑ _ : P I, b := Finset.sum_le_sum (fun D _ => hf I D)
      _ = (t.choose I.1.val.val : ℝ)*b := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hP]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow t I.1.val.val) hb
  have hAll : (Nat.card (Σ I : N, X I) : ℝ)*K ≤ 36*(2:ℝ)^t*b := by
    rw [Nat.card_sigma,Nat.cast_sum,Finset.sum_mul]
    calc
      _ ≤ ∑ _ : N, (2:ℝ)^t*b := Finset.sum_le_sum (fun I _ => hX I)
      _ = (Fintype.card N : ℝ)*((2:ℝ)^t*b) := by simp [nsmul_eq_mul]
      _ ≤ 36*((2:ℝ)^t*b) := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
      _ = _ := by ring
  have hu : (Nat.card {m : Op G B // EventOps event m} : ℝ) ≤
      (Nat.card (Σ I : N, X I) : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective (eventTransport event) (eventTransport event).injective
  have h := (mul_le_mul_of_nonneg_right hu hK).trans hAll
  have he : (Nat.card {m : Op G B // EventOps event m} : ℝ)*K =
    (Nat.card {m : Op G B // EventOps event m} : ℝ)*(a.factorial : ℝ)*(t.factorial : ℝ)/(t:ℝ)^(a*a) := by
    dsimp [K]; ring
  rwa [he] at h
end MO357489.Transport
open scoped BigOperators
namespace MO357489
abbrev HeavyLine (G : Type) [Fintype G] (m : ℕ) :=
  (Bool × G) × ↥((Finset.univ : Finset G).powersetCard m)
def heavyCell {G : Type} [Fintype G] {m : ℕ}
    (l : HeavyLine G m) (j : G) : G × G :=
  if l.1.1 then (j,l.1.2) else (l.1.2,j)
def heavyFits {G B : Type} [Fintype G] {k m : ℕ}
    (w : Fin k → HeavyLine G m) (f : G × G → B ⊕ Bool) : Prop :=
  Function.Injective (fun i => (w i).1) ∧
    ∀ i, ∀ j ∈ (w i).2.val, f (heavyCell (w i) j) = Sum.inr (w i).1.1
theorem heavyCell_eq_of_same_side {G : Type} [Fintype G] {m : ℕ}
    (l r : HeavyLine G m) (j j' : G) (hside : l.1.1 = r.1.1)
    (he : heavyCell l j = heavyCell r j') : l.1.2 = r.1.2 ∧ j = j' := by
  cases hl : l.1.1 <;> cases hr : r.1.1 <;> simp_all [heavyCell]
noncomputable def heavyPoint {G : Type} [Fintype G] {m : ℕ} (l : HeavyLine G m) :
    Fin m ≃ ↥l.2.val := by
  classical
  have h : Fintype.card ↥l.2.val = m :=
    (Fintype.card_coe _).trans (Finset.mem_powersetCard.mp l.2.property).2
  exact (Fin.castOrderIso h.symm).toEquiv.trans (Fintype.equivFin _).symm
noncomputable def heavyGrid {G : Type} [Fintype G] {k m : ℕ}
    (w : Fin k → HeavyLine G m) (p : Fin k × Fin m) : G × G :=
  heavyCell (w p.1) ((heavyPoint (w p.1) p.2).val)
theorem heavyGrid_injective {G B : Type} [Fintype G] {k m : ℕ}
    {w : Fin k → HeavyLine G m} {f : G × G → B ⊕ Bool}
    (hf : heavyFits w f) : Function.Injective (heavyGrid w) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have h1 := hf.2 i (heavyPoint (w i) j).val (heavyPoint (w i) j).property
  have h2 := hf.2 i' (heavyPoint (w i') j').val (heavyPoint (w i') j').property
  change f (heavyGrid w (i,j)) = _ at h1
  change f (heavyGrid w (i',j')) = _ at h2
  have hs : (w i).1.1 = (w i').1.1 := Sum.inr.inj (h1.symm.trans ((congrArg f he).trans h2))
  have hp := heavyCell_eq_of_same_side (w i) (w i') _ _ hs he
  have hii : i = i' := hf.1 (Prod.ext hs hp.1)
  subst i'
  have hjj : j = j' := (heavyPoint (w i)).injective (Subtype.ext hp.2)
  subst j'
  rfl
end MO357489
open scoped BigOperators

namespace MO357489
theorem heavy_fiber_card_le {G B : Type} [Fintype G] [Fintype B] (k m : ℕ)
    (w : Fin k → HeavyLine G m)
    [Fintype {f : G × G → B ⊕ Bool // heavyFits w f}] :
    Fintype.card {f : G × G → B ⊕ Bool // heavyFits w f} ≤
      (Fintype.card B + 2) ^ (Fintype.card G * Fintype.card G - k*m) := by
  classical
  by_cases h : Nonempty {f : G × G → B ⊕ Bool // heavyFits w f}
  · let R : G × G → Prop := fun p => ∃ j, heavyGrid w j = p
    let D := {p : G × G // ¬ R p}
    let W := {p : G × G // R p}
    let F : (Fin k × Fin m) ≃ W := Equiv.ofBijective (fun p => ⟨heavyGrid w p, ⟨p,rfl⟩⟩)
      ⟨fun _ _ he => heavyGrid_injective h.some.property (congrArg Subtype.val he),
       fun p => by obtain ⟨x,hx⟩ := p.property; exact ⟨x,Subtype.ext hx⟩⟩
    let : Fintype D := Fintype.ofFinite _
    let : Fintype W := Fintype.ofFinite _
    have wcard : Fintype.card W = k*m := by
      rw [← Fintype.card_congr F, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have dcard : Fintype.card D = Fintype.card G * Fintype.card G - k*m := by
      unfold D
      rw [Fintype.card_subtype_compl, Fintype.card_prod, wcard]
    let encode : {f : G × G → B ⊕ Bool // heavyFits w f} → (D → B ⊕ Bool) :=
      fun f p => f.val p.val
    have encInj : Function.Injective encode := by
      intro f g hfg
      apply Subtype.ext
      funext p
      by_cases hp : R p
      · obtain ⟨⟨i,j⟩,rfl⟩ := hp
        exact (f.property.2 i _ (heavyPoint (w i) j).property).trans
          (g.property.2 i _ (heavyPoint (w i) j).property).symm
      · exact congrFun hfg ⟨p,hp⟩
    have hub := Fintype.card_le_of_injective encode encInj
    rwa [Fintype.card_fun, Fintype.card_sum, Fintype.card_bool, dcard] at hub
  · have : IsEmpty {f : G × G → B ⊕ Bool // heavyFits w f} := ⟨fun f => h ⟨f⟩⟩
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
theorem heavy_tagged_core_count {G B : Type} [Fintype G] [Fintype B] (k m : ℕ)
    [Fintype {f : G × G → B ⊕ Bool // ∃ w : Fin k → HeavyLine G m, heavyFits w f}] :
    Fintype.card {f : G × G → B ⊕ Bool // ∃ w : Fin k → HeavyLine G m, heavyFits w f}
    ≤ (2 * Fintype.card G * (Fintype.card G).choose m)^k *
      (Fintype.card B + 2) ^ (Fintype.card G * Fintype.card G - k*m) := by
  classical
  let (w : Fin k → HeavyLine G m) : Fintype {f : G × G → B ⊕ Bool // heavyFits w f} :=
    Fintype.ofFinite _
  refine (card_union_le (fun (w : Fin k → HeavyLine G m) f => heavyFits w f)).trans ?_
  apply LE.le.trans (Finset.sum_le_sum (fun w _ => heavy_fiber_card_le k m w))
  simp [HeavyLine]
end MO357489
namespace MO357489
def legalCore {G B : Type} (f : G × G → B ⊕ G) : Prop :=
  ∀ p, ∀ g, f p = Sum.inr g → g = p.1 ∨ g = p.2
def decodeCore {G B : Type} (f : G × G → B ⊕ Bool) (p : G × G) : B ⊕ G :=
  match f p with
  | Sum.inl b => Sum.inl b
  | Sum.inr side => Sum.inr (if side then p.1 else p.2)
def tagCore {G B : Type} [DecidableEq G] (f : G × G → B ⊕ G) (p : G × G) : B ⊕ Bool :=
  match f p with
  | Sum.inl b => Sum.inl b
  | Sum.inr g => Sum.inr (g ≠ p.2)
theorem decode_tagCore {G B : Type} [DecidableEq G] {f : G × G → B ⊕ G}
    (hf : legalCore f) : decodeCore (tagCore f) = f := by
  funext p
  cases h : f p with
  | inl b => simp [decodeCore,tagCore,h]
  | inr g =>
    obtain hl | hr := hf p g h
    · by_cases he : g = p.2
      · simp [decodeCore,tagCore,h,he]
      · have hp : p.1 ≠ p.2 := hl ▸ he
        simp [decodeCore,tagCore,h,hl,hp]
    · simp [decodeCore,tagCore,h,hr]
theorem tagCore_right {G B : Type} [DecidableEq G] {f : G × G → B ⊕ G}
    {p : G × G} (h : f p = Sum.inr p.2) : tagCore f p = Sum.inr false := by
  simp [tagCore,h]
theorem tagCore_left {G B : Type} [DecidableEq G] {f : G × G → B ⊕ G}
    {p : G × G} (hn : p.1 ≠ p.2) (h : f p = Sum.inr p.1) :
    tagCore f p = Sum.inr true := by
  simp [tagCore,h,hn]
def semigroupHeavyFits {G B : Type} [Fintype G] {k m : ℕ}
    (w : Fin k → HeavyLine G m) (f : G × G → B ⊕ G) : Prop :=
  Function.Injective (fun i => (w i).1) ∧
    ∀ i, ∀ j ∈ (w i).2.val, j ≠ (w i).1.2 ∧ f (heavyCell (w i) j) = Sum.inr j
theorem semigroupHeavy_tagged {G B : Type} [Fintype G] [DecidableEq G] {k m : ℕ}
    {w : Fin k → HeavyLine G m} {f : G × G → B ⊕ G}
    (h : semigroupHeavyFits w f) : heavyFits w (tagCore f) := by
  refine ⟨h.1, ?_⟩
  intro i j hj
  obtain ⟨hne,hf⟩ := h.2 i j hj
  cases hs : (w i).1.1
  · exact tagCore_right (by simpa [heavyCell,hs] using hf)
  · exact tagCore_left (by simpa [heavyCell,hs] using hne)
      (by simpa [heavyCell,hs] using hf)
theorem heavy_semigroup_core_count {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] (k m : ℕ)
    [Fintype {f : G × G → B ⊕ G // legalCore f ∧
      ∃ w : Fin k → HeavyLine G m, semigroupHeavyFits w f}] :
    Fintype.card {f : G × G → B ⊕ G // legalCore f ∧
      ∃ w : Fin k → HeavyLine G m, semigroupHeavyFits w f}
    ≤ (2 * Fintype.card G * (Fintype.card G).choose m)^k *
      (Fintype.card B + 2) ^ (Fintype.card G * Fintype.card G - k*m) := by
  classical
  let : Fintype {f : G × G → B ⊕ Bool // ∃ w : Fin k → HeavyLine G m, heavyFits w f} :=
    Fintype.ofFinite _
  let encode : {f : G × G → B ⊕ G // legalCore f ∧
      ∃ w : Fin k → HeavyLine G m, semigroupHeavyFits w f} →
      {f : G × G → B ⊕ Bool // ∃ w : Fin k → HeavyLine G m, heavyFits w f} :=
    fun f => ⟨tagCore f.val, f.property.2.imp (fun _ hw => semigroupHeavy_tagged hw)⟩
  have hinj : Function.Injective encode := by
    intro f g hfg
    apply Subtype.ext
    calc
      f.val = decodeCore (tagCore f.val) := (decode_tagCore f.property.1).symm
      _ = decodeCore (tagCore g.val) := congrArg decodeCore (congrArg Subtype.val hfg)
      _ = g.val := decode_tagCore g.property.1
  exact (Fintype.card_le_of_injective encode hinj).trans (heavy_tagged_core_count k m)
end MO357489
namespace MO357489
theorem heavy_log_relative_bound (a m t : ℕ)
    (ha : 0 < a) (ht : 1 ≤ t)
    (hm : a ≤ 50*m) (hfit : 400*m ≤ a*a)
    (hcollar : (a : ℝ) / t ≤ (11/5 : ℝ) * Real.log t) :
    (2*(a : ℝ)*2^a)^400 * ((t : ℝ)+2)^(a*a-400*m) ≤
      (t : ℝ)^(a*a) * Real.exp (-(18/5 : ℝ)*a*Real.log t + 1200*a) := by
  have hat : 0 < (a : ℝ) := by exact_mod_cast ha
  have htt : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have htp : 0 < (t : ℝ) := by linarith
  have hfit' : (400 : ℝ)*m ≤ (a : ℝ)*a := by exact_mod_cast hfit
  have hm' : (a : ℝ) ≤ 50*m := by exact_mod_cast hm
  have hpow : 0 < (2*(a : ℝ)*2^a)^400 * ((t : ℝ)+2)^(a*a-400*m) := by positivity
  have hpow2 : 0 < (t : ℝ)^(a*a) * Real.exp (-(18/5 : ℝ)*a*Real.log t + 1200*a) := by positivity
  apply (Real.log_le_log_iff hpow hpow2).1
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  rw [Real.log_pow, Real.log_pow, Real.log_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast [Nat.cast_sub hfit]
  have hla := Real.log_le_sub_one_of_pos (x := 2*(a : ℝ)) (by positivity)
  have hl2 := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
  have hld : Real.log ((t : ℝ)+2) - Real.log t ≤ 2/(t : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (x := ((t : ℝ)+2)/t) (by positivity)
    rw [Real.log_div (by positivity) htp.ne'] at h
    have he : ((t : ℝ)+2)/t - 1 = 2/t := by field_simp; ring
    rwa [he] at h
  have hmono := Real.log_le_log htp (show (t : ℝ) ≤ (t : ℝ)+2 by linarith)
  have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg htt
  have hla' : 400*(Real.log (2*(a : ℝ)) + a*Real.log 2) ≤ 1200*a := by nlinarith
  have hgain : (a : ℝ)*a * (Real.log ((t : ℝ)+2) - Real.log t) ≤
      (22/5 : ℝ)*a*Real.log t := by
    calc
      (a : ℝ)*a * (Real.log ((t : ℝ)+2) - Real.log t) ≤ (a : ℝ)*a * (2/(t : ℝ)) :=
        mul_le_mul_of_nonneg_left hld (by positivity)
      _ = 2*a*((a : ℝ)/t) := by ring
      _ ≤ 2*a*((11/5 : ℝ)*Real.log t) := mul_le_mul_of_nonneg_left hcollar (by positivity)
      _ = _ := by ring
  have hloss : 8*(a : ℝ)*Real.log t ≤ 400*(m : ℝ)*Real.log ((t : ℝ)+2) := by
    calc
      8*(a : ℝ)*Real.log t ≤ 400*(m : ℝ)*Real.log t :=
        mul_le_mul_of_nonneg_right (by linarith) hlog
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
  nlinarith only [hla',hgain,hloss]
end MO357489
namespace MO357489.Compressible
open scoped BigOperators
abbrev Tag (q : ℕ) := Fin q ⊕ Bool
def decode {G B : Type} {q : ℕ} (d : Fin q ↪ B) (i : G × G) : Tag q → G ⊕ B
  | .inl c => .inr (d c)
  | .inr false => .inl i.1
  | .inr true => .inl i.2
theorem decode_injective_offdiag {G B : Type} {q : ℕ} (d : Fin q ↪ B)
    (i : G × G) (h : i.1 ≠ i.2) : Function.Injective (decode d i) := by
  intro x y he
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (d.injective (Sum.inr.inj he))
    | inr b => cases b <;> cases he
  | inr a =>
    cases y with
    | inl b => cases a <;> cases he
    | inr b =>
      cases a <;> cases b
      · rfl
      · exact False.elim (h (Sum.inl.inj he))
      · exact False.elim (h (Sum.inl.inj he).symm)
      · rfl
theorem card_tag_hits_alphabet {G B : Type} {q b : ℕ}
    (d : Fin q ↪ B) (i : G × G) (hi : i.1 ≠ i.2)
    (alphabet : Fin b → G ⊕ B)
    [Fintype {tag : Tag q // ∃ c, alphabet c = decode d i tag}] :
    Fintype.card {tag : Tag q // ∃ c, alphabet c = decode d i tag} ≤ b := by
  classical
  let pick (v : {tag : Tag q // ∃ c, alphabet c = decode d i tag}) := Classical.choose v.property
  have hinj : Function.Injective pick := by
    intro x y he
    apply Subtype.ext
    apply decode_injective_offdiag d i hi
    exact (Classical.choose_spec x.property).symm.trans
      ((congrArg alphabet he).trans (Classical.choose_spec y.property))
  simpa using Fintype.card_le_of_injective pick hinj
abbrev Sites (G : Type) [Fintype G] [DecidableEq G] (k : ℕ) :=
  MO357489.FreeCore.ChosenCols G k
abbrev Witness (G B : Type) [Fintype G] [DecidableEq G] (r k b : ℕ) :=
  Σ R : Sites G r, ↥R.val → (Sites G k × (Fin b → G ⊕ B))
def grid {G B : Type} [Fintype G] [DecidableEq G] {r k b : ℕ}
    (w : Witness G B r k b) : Finset (G × G) :=
  (Finset.univ.sigma (fun x : ↥w.1.val => (w.2 x).1.val)).map
    ⟨fun z => (z.1.val,z.2), by
      intro x y h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      change x.1.val = y.1.val at h1
      have he : x.1 = y.1 := Subtype.ext h1
      match x,y,he,h2 with
      | ⟨_,_⟩,⟨_,_⟩,rfl,rfl => rfl⟩
theorem grid_card {G B : Type} [Fintype G] [DecidableEq G] {r k b : ℕ}
    (w : Witness G B r k b) : (grid w).card = r*k := by
  classical
  rw [grid,Finset.card_map,Finset.card_sigma]
  have h (x : ↥w.1.val) : (w.2 x).1.val.card = k := (Finset.mem_powersetCard.mp (w.2 x).1.property).2
  simp_rw [h]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,
    (Finset.mem_powersetCard.mp w.1.property).2]
  rfl
theorem witness_card {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] (r k b : ℕ) :
    Fintype.card (Witness G B r k b) =
      (Fintype.card G).choose r *
      ((Fintype.card G).choose k * (Fintype.card G + Fintype.card B)^b)^r := by
  classical
  rw [Fintype.card_sigma]
  have card_s (x : ℕ) : Fintype.card (Sites G x) = (Fintype.card G).choose x := by
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
  have h (R : Sites G r) : Fintype.card (↥R.val → (Sites G k × (Fin b → G ⊕ B))) =
      ((Fintype.card G).choose k * (Fintype.card G + Fintype.card B)^b)^r := by
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,
      card_s,Fintype.card_coe,(Finset.mem_powersetCard.mp R.property).2]
  simp_rw [h]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_s]
  rfl
end MO357489.Compressible
namespace MO357489.Compressible
def grid_good {G B : Type} [Fintype G] [DecidableEq G] {q r k b : ℕ}
    (d : Fin q ↪ B) (w : Witness G B r k b) (i : G × G) (tag : Tag q) : Prop :=
  i.1 ≠ i.2 ∧ ∃ hx : i.1 ∈ w.1.val, ∃ c, (w.2 ⟨i.1,hx⟩).2 c = decode d i tag
theorem grid_good_card {G B : Type} [Fintype G] [DecidableEq G] {q r k b : ℕ}
    (d : Fin q ↪ B) (w : Witness G B r k b) (i : G × G)
    [Fintype {tag : Tag q // grid_good d w i tag}] :
    Fintype.card {tag : Tag q // grid_good d w i tag} ≤ b := by
  classical
  by_cases h : ∃ tag, grid_good d w i tag
  · obtain ⟨tag,hi,hx,_⟩ := h
    let A := (w.2 ⟨i.1,hx⟩).2
    let E : {tag : Tag q // grid_good d w i tag} ≃ {tag : Tag q // ∃ c, A c = decode d i tag} :=
      ⟨fun v => ⟨v.val, by obtain ⟨_,_,c,hc⟩ := v.property; exact ⟨c,hc⟩⟩,
        fun v => ⟨v.val,hi,hx,v.property⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr E]
    exact card_tag_hits_alphabet d i hi A
  · letI : IsEmpty {tag : Tag q // grid_good d w i tag} := ⟨fun v => h ⟨v.val,v.property⟩⟩
    simp
def CompressEvent {G B : Type} [Fintype G] [DecidableEq G] {q : ℕ}
    (d : Fin q ↪ B) (r k b : ℕ) (f : G × G → Tag q) : Prop :=
  ∃ w : Witness G B r k b, ∀ i ∈ grid w, grid_good d w i (f i)
theorem many_compressible_rows_fraction {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G]
    {q : ℕ} (d : Fin q ↪ B) (r k b : ℕ)
    [hFinal : Fintype {f : G × G → Tag q // CompressEvent d r k b f}] :
    (Fintype.card {f : G × G → Tag q // CompressEvent d r k b f} : ℝ) /
      ((q : ℝ)+2)^(Fintype.card G * Fintype.card G) ≤
      ((Fintype.card G).choose r : ℝ) *
      ((Fintype.card G).choose k * (Fintype.card G + Fintype.card B : ℝ)^b)^r *
       ((b : ℝ)/((q : ℝ)+2))^(r*k) := by
  classical
  let W := Witness G B r k b
  let X := G × G → Tag q
  let ev (w : W) (f : X) := ∀ i ∈ grid w, grid_good d w i (f i)
  let (w : W) : Fintype {f // ev w f} := Fintype.ofFinite _
  have cardTag : Fintype.card (Tag q) = q+2 := by simp [Tag]
  have eqX : Fintype.card X = (q+2)^(Fintype.card G*Fintype.card G) := by
    dsimp [X]
    rw [Fintype.card_fun,Fintype.card_prod,cardTag]
  have hX : 0 < Fintype.card X := by rw [eqX]; positivity
  have ev_le (w : W) : (Fintype.card {f // ev w f} : ℝ)/(Fintype.card X : ℝ) ≤
      ((b : ℝ)/((q : ℝ)+2))^(r*k) := by
    rw [← grid_card w]
    apply MO357489.FreeCore.dependent_fixed_sites_fraction (fun _ : G×G => Tag q)
      (grid w) (grid_good d w) (fun _ => by rw [cardTag]; positivity) _ (by positivity)
    intro i _
    rw [cardTag,Nat.cast_add,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast grid_good_card d w i) (by positivity)
  have h := @MO357489.FreeCore.union_probability X W _ _ ev _ hFinal hX _ ev_le
  rw [eqX, witness_card] at h
  push_cast at h
  change ((@Fintype.card {f : G × G → Tag q // CompressEvent d r k b f} hFinal : ℕ) : ℝ) /
    ((q:ℝ)+2)^(Fintype.card G*Fintype.card G) ≤ _ at h
  simpa only [mul_assoc] using h
end MO357489.Compressible
namespace MO357489.Compressible
noncomputable def HasAlphabetRow {G B : Type} [Fintype G] [DecidableEq G] {q : ℕ}
    (d : Fin q ↪ B) (k b : ℕ) (f : G × G → Tag q) (x : G) : Prop := by
  classical
  exact ∃ alphabet : Fin b → G ⊕ B,
    k+1 ≤ (Finset.univ.filter (fun y => ∃ c, alphabet c = decode d (x,y) (f (x,y)))).card
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem alphabet_rows_yield_compress_event {G B : Type} [Fintype G] [DecidableEq G] {q : ℕ}
    (d : Fin q ↪ B) (r k b : ℕ) (f : G × G → Tag q)
    (h : r ≤ (Finset.univ.filter (HasAlphabetRow d k b f)).card) :
    CompressEvent d r k b f := by
  classical
  obtain ⟨R,hR,hr⟩ := Finset.exists_subset_card_eq h
  let W : Sites G r := ⟨R,by simp [Finset.mem_powersetCard,hr]⟩
  have row (x : ↥R) : ∃ T : Sites G k, ∃ A : Fin b → G ⊕ B,
      ∀ y ∈ T.val, x.val ≠ y ∧ ∃ c, A c = decode d (x.val,y) (f (x.val,y)) := by
    obtain ⟨A,hA⟩ := (Finset.mem_filter.mp (hR x.property)).2
    let U := Finset.univ.filter (fun y => ∃ c, A c = decode d (x.val,y) (f (x.val,y)))
    have hk : k ≤ (U.erase x.val).card := by
      have sub : U ⊆ insert x.val (U.erase x.val) := by
        intro y hy
        by_cases he : y = x.val
        · subst y; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hy⟩)
      have hs := Finset.card_le_card sub
      have hh := Finset.card_insert_le x.val (U.erase x.val)
      change k+1 ≤ U.card at hA
      omega
    obtain ⟨V,hV,hk'⟩ := Finset.exists_subset_card_eq hk
    refine ⟨⟨V,by simp [Finset.mem_powersetCard,hk']⟩,A,?_⟩
    intro y hy
    have hmem := Finset.mem_erase.mp (hV hy)
    exact ⟨hmem.1.symm,(Finset.mem_filter.mp hmem.2).2⟩
  choose T A hT using row
  let w : Witness G B r k b := ⟨W,fun x => (T x,A x)⟩
  refine ⟨w,?_⟩
  intro i hi
  obtain ⟨⟨x,y⟩,hy,rfl⟩ := Finset.mem_map.mp hi
  have hmem := (Finset.mem_sigma.mp hy).2
  obtain ⟨he,c,hc⟩ := hT x y hmem
  exact ⟨he,x.property,c,hc⟩
end MO357489.Compressible
namespace MO357489.Compressible
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem many_actual_alphabet_rows_fraction {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G]
    {q : ℕ} (d : Fin q ↪ B) (r k b : ℕ)
    [hCount : Fintype {f : G × G → Tag q //
      r ≤ (Finset.univ.filter (HasAlphabetRow d k b f)).card}] :
    (Fintype.card {f : G × G → Tag q //
      r ≤ (Finset.univ.filter (HasAlphabetRow d k b f)).card} : ℝ) /
      ((q : ℝ)+2)^(Fintype.card G * Fintype.card G) ≤
      ((Fintype.card G).choose r : ℝ) *
      ((Fintype.card G).choose k * (Fintype.card G + Fintype.card B : ℝ)^b)^r *
       ((b : ℝ)/((q : ℝ)+2))^(r*k) := by
  letI : Fintype {f : G × G → Tag q // CompressEvent d r k b f} := Fintype.ofFinite _
  let A := {f : G × G → Tag q // r ≤ (Finset.univ.filter (HasAlphabetRow d k b f)).card}
  let T := {f : G × G → Tag q // CompressEvent d r k b f}
  let inj : A → T := fun f => ⟨f.val,alphabet_rows_yield_compress_event d r k b f.val f.property⟩
  have hI : Function.Injective inj := by
    intro f g he
    exact Subtype.ext (congrArg (fun z : T => z.val) he)
  have h := Fintype.card_le_of_injective inj hI
  exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans
    (many_compressible_rows_fraction d r k b)
end MO357489.Compressible
namespace MO357489.Compressible
theorem compressible_central_budget (a t q k : ℝ) (ht : 1 < t)
    (hlog : 500 ≤ Real.log t)
    (hlo : (9/5)*t*Real.log t ≤ a) (hhi : a ≤ (11/5)*t*Real.log t)
    (hq : t ≤ q+2) (hk0 : 0 ≤ k) (hk : k ≤ a)
    (hlarge : (49/50)*a ≤ k+2) :
    10*Real.log a + 70*Real.log (a+t) + 10*a*Real.log 2 +
      10*k*(Real.log 7 - Real.log (q+2)) ≤ -9*a*Real.log t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := by linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hlo
  have hN := MO357489.LargeDefect.central_log_total a t ht0 ha.le hlog hhi
  have hA := (Real.log_le_log ha (show a ≤ a+t by linarith)).trans hN
  have hQ := Real.log_le_log ht0 hq
  have h2 : Real.log 2 ≤ 1 := by
    have hz := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hz
    exact hz
  have h7 : Real.log 7 ≤ 6 := by
    have hz := Real.log_le_sub_one_of_pos (show (0:ℝ) < 7 by norm_num)
    norm_num at hz
    exact hz
  have hm := mul_le_mul_of_nonneg_left (show Real.log 7 - Real.log (q+2) ≤ 6-Real.log t by linarith)
    (show 0 ≤ 10*k by positivity)
  have haL := mul_le_mul_of_nonneg_left hlog ha.le
  have hNM := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 10*a by positivity)
  have hlk := mul_le_mul_of_nonneg_right hlarge hL.le
  have htl := mul_le_mul_of_nonneg_right (show 1 ≤ t by linarith) hL.le
  have hbig : 200 ≤ a := by linarith
  have hLbig := mul_le_mul_of_nonneg_right hbig hL.le
  linarith
end MO357489.Compressible
namespace MO357489.Compressible
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem ten_compressible_rows_central_density {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G]
    {q : ℕ} (d : Fin q ↪ B) (k : ℕ)
    (ht : 1 < Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ))
    (hq : Fintype.card B ≤ q+2) (hk : k ≤ Fintype.card G)
    (hlarge : (49/50)*(Fintype.card G : ℝ) ≤ (k:ℝ)+2)
    [hCount : Fintype {f : G × G → Tag q // 10 ≤
      (Finset.univ.filter (HasAlphabetRow d k 7 f)).card}] :
    (Fintype.card {f : G × G → Tag q // 10 ≤
      (Finset.univ.filter (HasAlphabetRow d k 7 f)).card} : ℝ) /
      ((q : ℝ)+2)^(Fintype.card G * Fintype.card G) ≤
      Real.exp (-9*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  let a := Fintype.card G
  let t := Fintype.card B
  have ha : (0:ℝ) < a := lt_of_lt_of_le (by
    have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hL : 0 < Real.log (t:ℝ) := by linarith
    positivity) hlo
  have hn : (0:ℝ) < (a:ℝ)+t := by positivity
  have hq0 : (0:ℝ) < (q:ℝ)+2 := by positivity
  have hR : (0:ℝ) < 7/((q:ℝ)+2) := by positivity
  have ho := many_actual_alphabet_rows_fraction d 10 k 7 (hCount := hCount)
  apply ho.trans
  change (a.choose 10 : ℝ) * ((a.choose k : ℝ)*((a:ℝ)+t)^7)^10 *
    (7/((q:ℝ)+2))^(10*k) ≤ _
  have h1 : (a.choose 10 : ℝ) ≤ (a:ℝ)^10 := by exact_mod_cast Nat.choose_le_pow a 10
  have h2 : (a.choose k : ℝ) ≤ (2:ℝ)^a := by exact_mod_cast Nat.choose_le_two_pow a k
  apply le_trans (b := (a:ℝ)^10 * ((2:ℝ)^a*((a:ℝ)+t)^7)^10 * (7/((q:ℝ)+2))^(10*k))
  · gcongr
  · rw [show (a:ℝ)^10 = Real.exp (10*Real.log (a:ℝ)) by
        rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log ha],
      show ((2:ℝ)^a*((a:ℝ)+t)^7)^10 = Real.exp (10*((a:ℝ)*Real.log 2+7*Real.log ((a:ℝ)+t))) by
        rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,
          Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),
          show (7:ℝ) = ((7:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hn],
      show (7/((q:ℝ)+2))^(10*k) = Real.exp (10*(k:ℝ)*(Real.log 7 - Real.log ((q:ℝ)+2))) by
        rw [← Real.log_div (by norm_num : (7:ℝ) ≠ 0) hq0.ne',
          show 10*(k:ℝ) = (((10*k):ℕ):ℝ) by push_cast <;> rfl,
          Real.exp_nat_mul,Real.exp_log hR], ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hb := compressible_central_budget a t q k (by exact_mod_cast ht) hlog hlo hhi
      (by exact_mod_cast hq) (by positivity) (by exact_mod_cast hk) hlarge
    linarith
end MO357489.Compressible
namespace MO357489.Mode
open scoped BigOperators
abbrev Tag (B : Type) := B ⊕ Bool
abbrev Core (G B : Type) := G × G → Tag B
def decode {G B : Type} (i : G × G) : Tag B → G ⊕ B
  | .inl b => .inr b
  | .inr false => .inl i.1
  | .inr true => .inl i.2
def anchorAction {G B : Type} (g : G) (u : G → Tag B) (v : B → G ⊕ B) : G ⊕ B → G ⊕ B
  | .inl x => decode (g,x) (u x)
  | .inr b => v b
theorem cell_fibre_count {G B : Type} [Fintype B]
    (g : G) (u : G → Tag B) (v : B → G ⊕ B) (i : G × G) (z : G ⊕ B)
    (M : ℕ) (hd : Nat.card {b : B // v b = z} ≤ M) :
    Nat.card {j : Tag B // anchorAction g u v (decode i j) = z} ≤ M+2 := by
  let f : {j : Tag B // anchorAction g u v (decode i j) = z} → ({b : B // v b = z} ⊕ Bool)
    | ⟨.inl b,h⟩ => .inl ⟨b,h⟩
    | ⟨.inr e,_⟩ => .inr e
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    cases x <;> cases y <;> simp [f] at h
    · apply Subtype.ext
      exact congrArg Sum.inl (congrArg Subtype.val h)
    · subst_vars; rfl
  refine (Nat.card_le_card_of_injective f hi).trans ?_
  rw [Nat.card_sum]
  norm_num [Nat.card_eq_fintype_card]
  omega
noncomputable def rowRepresentatives {G S : Type} [Fintype G] [DecidableEq G]
    (A : G → S) : Finset G := by
  classical
  let D := Finset.univ.image A
  exact (Finset.univ : Finset (↥D)).image (fun z =>
    Classical.choose (Finset.mem_image.mp z.property))
theorem rowRepresentatives_cover {G S : Type} [Fintype G] [DecidableEq G]
    (A : G → S) (x : G) :
    ∃ y ∈ rowRepresentatives A, A y = A x := by
  classical
  let D := Finset.univ.image A
  let z : ↥D := ⟨A x, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  refine ⟨Classical.choose (Finset.mem_image.mp z.property), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
  · exact (Classical.choose_spec (Finset.mem_image.mp z.property)).2
theorem rowRepresentatives_card {G S : Type} [Fintype G] [DecidableEq G]
    (A : G → S) :
    (rowRepresentatives A).card ≤ (@Finset.image G S (Classical.decEq S) A Finset.univ).card := by
  classical
  have h := Finset.card_image_le (s := (Finset.univ : Finset (↥(@Finset.image G S
    (Classical.decEq S) A Finset.univ))))
    (f := fun z => Classical.choose (Finset.mem_image.mp z.property))
  change (rowRepresentatives A).card ≤ _ at h
  simpa only [Finset.card_univ,Fintype.card_coe] using h
end MO357489.Mode
namespace MO357489.Mode
open scoped BigOperators
def HasCompletion {G B : Type} (g : G) (u : G → Tag B) (v : B → G ⊕ B)
    (f : Core G B) : Prop :=
  (∀ x, f (g,x) = u x) ∧
  ∃ m : (G ⊕ B) → (G ⊕ B) → (G ⊕ B),
    (∀ x y z, m (m x y) z = m x (m y z)) ∧
    (∀ x y, m (.inl x) (.inl y) = decode (x,y) (f (x,y))) ∧
    (∀ b, m (.inl g) (.inr b) = v b)
theorem legal_anchor_fibre {G B : Type} (g : G) (u : G → Tag B) (v : B → G ⊕ B)
    (f : Core G B) (hf : HasCompletion g u v f) (x y r : G)
    (h : decode (g,x) (u x) = decode (g,r) (u r)) :
    anchorAction g u v (decode (x,y) (f (x,y))) =
     anchorAction g u v (decode (r,y) (f (r,y))) := by
  obtain ⟨he,m,ha,hc,hs⟩ := hf
  have act : ∀ z, anchorAction g u v z = m (.inl g) z := by
    intro z
    cases z with
    | inl k => exact ((hc g k).trans (congrArg (decode (g,k)) (he k))).symm
    | inr b => exact (hs b).symm
  have hg : m (.inl g) (.inl x) = m (.inl g) (.inl r) := by
    rw [← act, ← act]
    exact h
  simp only [act,← hc,← ha,hg]
theorem recorded_rows_fibre {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (g : G) (u : G → Tag B) (v : B → G ⊕ B) (R : Finset G)
    (cover : ∀ x, ∃ r ∈ R, decode (g,x) (u x) = decode (g,r) (u r))
    (M : ℕ) (hd : ∀ z, Nat.card {b : B // v b = z} ≤ M)
    (rec : ↥R × G → Tag B) :
    Nat.card {f : Core G B // HasCompletion g u v f ∧
      ∀ (r : ↥R) (y : G), f (r.val,y) = rec (r,y)} ≤
      (M+2)^((Fintype.card G - R.card)*Fintype.card G) := by
  classical
  let U := {i : G × G // i.1 ∉ R}
  let C := {f : Core G B // HasCompletion g u v f ∧
      ∀ (r : ↥R) (y : G), f (r.val,y) = rec (r,y)}
  have chooseR (x : G) : ∃ r : ↥R, decode (g,x) (u x) = decode (g,r.val) (u r.val) := by
    obtain ⟨r,hr,he⟩ := cover x
    exact ⟨⟨r,hr⟩,he⟩
  choose rep hrep using chooseR
  let val (i : U) := anchorAction g u v
    (decode ((rep i.val.1).val,i.val.2) (rec (rep i.val.1,i.val.2)))
  let K (i : U) := {j : Tag B // anchorAction g u v (decode i.val j) = val i}
  let F (f : C) (i : U) : K i := ⟨f.val i.val, by
    obtain ⟨⟨x,y⟩,hx⟩ := i
    dsimp [val]
    rw [← f.property.2 (rep x) y]
    exact legal_anchor_fibre g u v f.val f.property.1 x y (rep x).val (hrep x)⟩
  have hF : Function.Injective F := by
    intro f h eq
    apply Subtype.ext
    funext i
    obtain ⟨x,y⟩ := i
    by_cases hx : x ∈ R
    · exact (f.property.2 ⟨x,hx⟩ y).trans (h.property.2 ⟨x,hx⟩ y).symm
    · exact congrArg (fun z : K ⟨(x,y),hx⟩ => z.val) (congrFun eq ⟨(x,y),hx⟩)
  have equ : U ≃ ({x : G // x ∉ R} × G) :=
    ⟨fun i => (⟨i.val.1,i.property⟩,i.val.2), fun i => ⟨(i.1.val,i.2),i.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hU : Fintype.card U = (Fintype.card G-R.card)*Fintype.card G := by
    rw [Fintype.card_congr equ,Fintype.card_prod,Fintype.card_subtype_compl,Fintype.card_coe]
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _ : U, (M+2) := Finset.prod_le_prod' (fun i _ => cell_fibre_count g u v i.val (val i) M (hd (val i)))
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,hU]
theorem fixed_anchor_mode_count {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (g : G) (u : G → Tag B) (v : B → G ⊕ B) (R : Finset G)
    (cover : ∀ x, ∃ r ∈ R, decode (g,x) (u x) = decode (g,r) (u r))
    (M : ℕ) (hd : ∀ z, Nat.card {b : B // v b = z} ≤ M) :
    Nat.card {f : Core G B // HasCompletion g u v f} ≤
      (Fintype.card B+2)^(R.card*Fintype.card G) *
      (M+2)^((Fintype.card G-R.card)*Fintype.card G) := by
  classical
  let X := ↥R × G → Tag B
  let C (rec : X) := {f : Core G B // HasCompletion g u v f ∧
      ∀ (r : ↥R) (y : G), f (r.val,y) = rec (r,y)}
  let F (f : {f : Core G B // HasCompletion g u v f}) : Σ rec : X, C rec :=
    ⟨fun i => f.val (i.1.val,i.2), f.val,f.property,fun _ _ => rfl⟩
  have inj : Function.Injective F := by
    intro f g h
    exact Subtype.ext (congrArg (fun z : Σ rec : X, C rec => z.2.val) h)
  have hX : Fintype.card X = (Fintype.card B+2)^(R.card*Fintype.card G) := by
    dsimp [X]
    rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_coe]
  refine (Nat.card_le_card_of_injective F inj).trans ?_
  rw [@Nat.card_sigma _ _ _ (fun _ => by dsimp [C]; infer_instance)]
  calc
    _ ≤ ∑ _ : X, (M+2)^((Fintype.card G-R.card)*Fintype.card G) :=
      Finset.sum_le_sum (fun rec _ => recorded_rows_fibre g u v R cover M hd rec)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hX]; rfl
end MO357489.Mode
namespace MO357489.Mode
def RightSites {G B : Type} [Fintype G] [DecidableEq G] [DecidableEq B]
    (g : G) (u : G → Tag B) : Finset G :=
  Finset.univ.filter (fun x => x ≠ g ∧ decode (g,x) (u x) = Sum.inl x)
theorem anchor_image_le {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (g : G) (u : G → Tag B) :
    (@Finset.image G (G ⊕ B) (Classical.decEq _) (fun x => decode (g,x) (u x)) Finset.univ).card ≤
      Fintype.card B + (RightSites g u).card + 1 := by
  classical
  letI : DecidableEq (G ⊕ B) := Classical.decEq _
  let D : Finset (G ⊕ B) := (Finset.univ : Finset B).map ⟨Sum.inr,Sum.inr_injective⟩
  let U : Finset (G ⊕ B) := (RightSites g u).map ⟨Sum.inl,Sum.inl_injective⟩
  let V := insert (Sum.inl g) U
  have hd : D.card = Fintype.card B := by simp [D]
  have hu : U.card = (RightSites g u).card := by simp [U]
  have hv : V.card ≤ U.card+1 := Finset.card_insert_le _ _
  have hs : @Finset.image G (G⊕B) (Classical.decEq _) (fun x => decode (g,x) (u x)) Finset.univ ⊆ D ∪ V := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    generalize hh : u x = tag
    cases tag with
    | inl b =>
      exact Finset.mem_union_left V (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)
    | inr b =>
      cases b
      · exact Finset.mem_union_right D (Finset.mem_insert_self _ _)
      · by_cases hx : x = g
        · subst x
          exact Finset.mem_union_right D (Finset.mem_insert_self _ _)
        · apply Finset.mem_union_right D
          apply Finset.mem_insert_of_mem
          refine Finset.mem_map.mpr ⟨x,?_,rfl⟩
          letI : DecidableEq (G ⊕ B) := instDecidableEqSum
          unfold RightSites
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,by rw [hh]; rfl⟩
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_union_le D V
  omega
theorem unrestricted_rows_monotone (P Q a r R : ℕ) (hP : P ≤ Q) (hr : r ≤ R) (hR : R ≤ a) :
    Q^(r*a) * P^((a-r)*a) ≤ Q^(R*a) * P^((a-R)*a) := by
  have hw : a-r = (R-r)+(a-R) := by omega
  have hq : R = r+(R-r) := by omega
  conv_lhs => rw [hw,Nat.add_mul,pow_add,← mul_assoc]
  have hpow : Q^(R*a) = Q^(r*a)*Q^((R-r)*a) := by
    rw [← pow_add, ← Nat.add_mul, ← hq]
  rw [hpow]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
theorem light_anchor_mode_count {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (g : G) (u : G → Tag B) (v : B → G ⊕ B) (R : ℕ)
    (ht : 6 ≤ Fintype.card B) (hR : R ≤ Fintype.card G)
    (hLight : Fintype.card B+(RightSites g u).card+2 ≤ R)
    (hDef : ∀ z, Nat.card {b : B // v b = z} ≤ Fintype.card B-6) :
    Nat.card {f : Core G B // HasCompletion g u v f} ≤
      (Fintype.card B+2)^(R*Fintype.card G) *
      (Fintype.card B-4)^((Fintype.card G-R)*Fintype.card G) := by
  let A (x : G) := decode (g,x) (u x)
  let S := insert g (rowRepresentatives A)
  have hS : S.card ≤ R := by
    have h1 := rowRepresentatives_card A
    have h2 := anchor_image_le g u
    have h3 := Finset.card_insert_le g (rowRepresentatives A)
    change S.card ≤ _ at h3
    change (rowRepresentatives A).card ≤ _ at h1
    change (rowRepresentatives A).card ≤ (@Finset.image G (G ⊕ B) (Classical.decEq _)
      (fun x => decode (g,x) (u x)) Finset.univ).card at h1
    omega
  have cover (x : G) : ∃ r ∈ S, A x = A r := by
    obtain ⟨r,hr,he⟩ := rowRepresentatives_cover A x
    exact ⟨r, Finset.mem_insert_of_mem hr,he.symm⟩
  have hb := fixed_anchor_mode_count g u v S cover (Fintype.card B-6) hDef
  rw [show Fintype.card B-6+2 = Fintype.card B-4 by omega] at hb
  exact hb.trans (unrestricted_rows_monotone _ _ _ _ _ (by omega) hS hR)
end MO357489.Mode
namespace MO357489.Mode
open scoped BigOperators
theorem fixed_known_anchor_mode_count {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (g : G) (u : G → Tag B) (v : B → G ⊕ B) (R : Finset G)
    (hg : g ∈ R)
    (cover : ∀ x, ∃ r ∈ R, decode (g,x) (u x) = decode (g,r) (u r))
    (M : ℕ) (hd : ∀ z, Nat.card {b : B // v b = z} ≤ M) :
    Nat.card {f : Core G B // HasCompletion g u v f} ≤
      (Fintype.card B+2)^((R.card-1)*Fintype.card G) *
      (M+2)^((Fintype.card G-R.card)*Fintype.card G) := by
  classical
  let R' := R.erase g
  let X := ↥R' × G → Tag B
  let restore (rec : X) (i : ↥R × G) : Tag B :=
    if h : i.1.val = g then u i.2
    else rec (⟨i.1.val, Finset.mem_erase.mpr ⟨h,i.1.property⟩⟩,i.2)
  let C (rec : X) := {f : Core G B // HasCompletion g u v f ∧
      ∀ (r : ↥R) (y : G), f (r.val,y) = restore rec (r,y)}
  let F (f : {f : Core G B // HasCompletion g u v f}) : Σ rec : X, C rec :=
    ⟨fun i => f.val (i.1.val,i.2), f.val,f.property,by
      intro r y
      dsimp [restore]
      by_cases h : r.val = g
      · rw [if_pos h,h]; exact f.property.1 y
      · rw [if_neg h]⟩
  have inj : Function.Injective F := by
    intro f g h
    exact Subtype.ext (congrArg (fun z : Σ rec : X, C rec => z.2.val) h)
  have hX : Fintype.card X = (Fintype.card B+2)^((R.card-1)*Fintype.card G) := by
    dsimp [X,R']
    rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_coe,Finset.card_erase_of_mem hg]
  refine (Nat.card_le_card_of_injective F inj).trans ?_
  rw [@Nat.card_sigma _ _ _ (fun _ => by dsimp [C]; infer_instance)]
  calc
    _ ≤ ∑ _ : X, (M+2)^((Fintype.card G-R.card)*Fintype.card G) :=
      Finset.sum_le_sum (fun rec _ => recorded_rows_fibre g u v R cover M hd (restore rec))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hX]; rfl
end MO357489.Mode
namespace MO357489.Mode
open scoped BigOperators
theorem known_anchor_monotone (P Q a r R : ℕ) (hP : P ≤ Q) (hp : 0 < r)
    (hr : r ≤ R) (hR : R ≤ a) :
    Q^((r-1)*a) * P^((a-r)*a) ≤ Q^((R-1)*a) * P^((a-R)*a) := by
  have hw : a-r = (R-r)+(a-R) := by omega
  have hq : R-1 = (r-1)+(R-r) := by omega
  conv_lhs => rw [hw,Nat.add_mul,pow_add,← mul_assoc]
  have hpow : Q^((R-1)*a) = Q^((r-1)*a)*Q^((R-r)*a) := by
    rw [← pow_add, ← Nat.add_mul, ← hq]
  rw [hpow]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
theorem light_known_anchor_mode_count {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (g : G) (u : G → Tag B) (v : B → G ⊕ B) (R : ℕ)
    (ht : 6 ≤ Fintype.card B) (hR : R ≤ Fintype.card G)
    (hLight : Fintype.card B+(RightSites g u).card+2 ≤ R)
    (hDef : ∀ z, Nat.card {b : B // v b = z} ≤ Fintype.card B-6) :
    Nat.card {f : Core G B // HasCompletion g u v f} ≤
      (Fintype.card B+2)^((R-1)*Fintype.card G) *
      (Fintype.card B-4)^((Fintype.card G-R)*Fintype.card G) := by
  let A (x : G) := decode (g,x) (u x)
  let S := insert g (rowRepresentatives A)
  have hS : S.card ≤ R := by
    have h1 := rowRepresentatives_card A
    have h2 := anchor_image_le g u
    have h3 := Finset.card_insert_le g (rowRepresentatives A)
    change S.card ≤ _ at h3
    change (rowRepresentatives A).card ≤ (@Finset.image G (G ⊕ B) (Classical.decEq _)
      (fun x => decode (g,x) (u x)) Finset.univ).card at h1
    omega
  have hg : g ∈ S := Finset.mem_insert_self _ _
  have cover (x : G) : ∃ r ∈ S, A x = A r := by
    obtain ⟨r,hr,he⟩ := rowRepresentatives_cover A x
    exact ⟨r, Finset.mem_insert_of_mem hr,he.symm⟩
  have hb := fixed_known_anchor_mode_count g u v S hg cover (Fintype.card B-6) hDef
  rw [show Fintype.card B-6+2 = Fintype.card B-4 by omega] at hb
  exact hb.trans (known_anchor_monotone _ _ _ _ _ (by omega)
    (Finset.card_pos.mpr ⟨g,hg⟩) hS hR)
def ModeDefectSix {G B : Type} [Fintype B] (v : B → G ⊕ B) : Prop :=
  ∀ z, Nat.card {b : B // v b = z} ≤ Fintype.card B-6
def BadAnchor {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (g : G) (L : ℕ) (f : Core G B) : Prop :=
  let u (x : G) := f (g,x)
  (RightSites g u).card ≤ L ∧ ∃ v, ModeDefectSix v ∧ HasCompletion g u v f
theorem bad_anchor_count {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (g : G) (L : ℕ) (ht : 6 ≤ Fintype.card B)
    (hR : Fintype.card B+L+2 ≤ Fintype.card G) :
    Nat.card {f : Core G B // BadAnchor g L f} ≤
      (Fintype.card B+2)^((Fintype.card B+L+2)*Fintype.card G) *
      (Fintype.card B-4)^((Fintype.card G-(Fintype.card B+L+2))*Fintype.card G) *
      (Fintype.card G+Fintype.card B)^Fintype.card B := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let R := t+L+2
  let X := (G → Tag B) × (B → G ⊕ B)
  let K (uv : X) := {f : Core G B // (RightSites g uv.1).card ≤ L ∧
    ModeDefectSix uv.2 ∧ HasCompletion g uv.1 uv.2 f}
  let C := {f : Core G B // BadAnchor g L f}
  let F (f : C) : Σ uv : X, K uv :=
    ⟨(fun x => f.val (g,x), Classical.choose f.property.2),
      f.val,f.property.1,(Classical.choose_spec f.property.2).1,(Classical.choose_spec f.property.2).2⟩
  have hF : Function.Injective F := by
    intro f g h
    exact Subtype.ext (congrArg (fun z : Σ uv : X, K uv => z.2.val) h)
  have hf (uv : X) : Nat.card (K uv) ≤ (t+2)^((R-1)*a)*(t-4)^((a-R)*a) := by
    by_cases he : Nonempty (K uv)
    · obtain ⟨f⟩ := he
      refine (Nat.card_le_card_of_injective
        (fun x : K uv => (⟨x.val,x.property.2.2⟩ : {f // HasCompletion g uv.1 uv.2 f}))
        (fun x y h => Subtype.ext (congrArg (fun z : {f // HasCompletion g uv.1 uv.2 f} => z.val) h))).trans ?_
      exact light_known_anchor_mode_count g uv.1 uv.2 R ht hR (by
        dsimp [R,t]
        have hp := f.property.1
        omega) f.property.2.1
    · letI : IsEmpty (K uv) := ⟨fun f => he ⟨f⟩⟩
      simp
  have hX : Fintype.card X = (t+2)^a*(a+t)^t := by
    dsimp [X,t,a]
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_sum,Fintype.card_sum,Fintype.card_bool]
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  rw [@Nat.card_sigma _ _ _ (fun _ => by dsimp [K]; infer_instance)]
  calc
    _ ≤ ∑ _ : X, (t+2)^((R-1)*a)*(t-4)^((a-R)*a) :=
      Finset.sum_le_sum (fun uv _ => hf uv)
    _ = ((t+2)^a*(a+t)^t) * ((t+2)^((R-1)*a)*(t-4)^((a-R)*a)) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hX]
      rfl
    _ = _ := by
      have he : R*a = a+(R-1)*a := by
        calc
          R*a = (1+(R-1))*a := by congr 1; dsimp [R]; omega
          _ = _ := by rw [Nat.add_mul,Nat.one_mul]
      change _ = (t+2)^(R*a)*(t-4)^((a-R)*a)*(a+t)^t
      rw [he,pow_add]
      ac_rfl
end MO357489.Mode
namespace MO357489.Mode
open scoped BigOperators
theorem some_bad_anchor_count {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (L : ℕ) (ht : 6 ≤ Fintype.card B)
    (hR : Fintype.card B+L+2 ≤ Fintype.card G) :
    Nat.card {f : Core G B // ∃ g, BadAnchor g L f} ≤
      Fintype.card G * ((Fintype.card B+2)^((Fintype.card B+L+2)*Fintype.card G) *
      (Fintype.card B-4)^((Fintype.card G-(Fintype.card B+L+2))*Fintype.card G) *
      (Fintype.card G+Fintype.card B)^Fintype.card B) := by
  classical
  let C (g : G) := {f : Core G B // BadAnchor g L f}
  let F (f : {f : Core G B // ∃ g, BadAnchor g L f}) : Σ g, C g :=
    ⟨Classical.choose f.property,f.val,Classical.choose_spec f.property⟩
  have hF : Function.Injective F := by
    intro f g h
    exact Subtype.ext (congrArg (fun z : Σ g, C g => z.2.val) h)
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  rw [@Nat.card_sigma _ _ _ (fun _ => by dsimp [C]; infer_instance)]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun g _ => bad_anchor_count (B := B) g L ht hR)
  simpa only [C,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.cast_id] using h
end MO357489.Mode
namespace MO357489.Mode
theorem central_mode_log_count (a t R : ℝ) (ht : 6 ≤ t)
    (hlog : 500 ≤ Real.log t) (hlo : (9/5)*t*Real.log t ≤ a)
    (hhi : a ≤ (11/5)*t*Real.log t) (hR : 0 ≤ R) (hSmall : R ≤ t + a/50 + 2) :
    R*a*Real.log ((t+2)/t) + (a-R)*a*Real.log ((t-4)/t) +
      t*Real.log (a+t) ≤ -(34/5)*a*Real.log t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := by linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hlo
  have hTL := mul_le_mul_of_nonneg_left hlog ht0.le
  have haT : 900*t ≤ a := by linarith
  have hs : R ≤ a/40 := by linarith
  have hm1 := Real.log_le_sub_one_of_pos (show 0 < (t+2)/t by positivity)
  have hm2 := Real.log_le_sub_one_of_pos (show 0 < (t-4)/t by
    apply div_pos _ ht0; linarith)
  have h1 : Real.log ((t+2)/t) ≤ 2/t := by
    apply hm1.trans_eq
    field_simp
    ring
  have h2 : Real.log ((t-4)/t) ≤ -4/t := by
    apply hm2.trans_eq
    field_simp
    ring
  have hRA : 0 ≤ (a-R)*a := mul_nonneg (by linarith) ha.le
  have h11 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R*a by positivity)
  have h22 := mul_le_mul_of_nonneg_left h2 hRA
  have hS := mul_le_mul_of_nonneg_right hs (show 0 ≤ a/t by positivity)
  have hAA : (9/5)*a*Real.log t ≤ (a*a)/t := by
    apply (le_div_iff₀ ht0).2
    nlinarith [mul_le_mul_of_nonneg_right hlo ha.le]
  have hN := MO357489.LargeDefect.central_log_total a t ht0 ha.le hlog hhi
  have hCN := mul_le_mul_of_nonneg_left hN ht0.le
  have hC : t*Real.log (a+t) ≤ a := by linarith
  have hAL := mul_le_mul_of_nonneg_left hlog ha.le
  ring_nf at h11 h22 hS hAA ⊢
  linarith
end MO357489.Mode
namespace MO357489.Mode
theorem some_bad_anchor_central_normalized {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] (L : ℕ)
    (ht : 6 ≤ Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ))
    (hLight : (L:ℝ) ≤ (Fintype.card G : ℝ)/50)
    (hR : Fintype.card B+L+2 ≤ Fintype.card G) :
    (Nat.card {f : Core G B // ∃ g, BadAnchor g L f} : ℝ) *
      (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
      Real.exp (-5*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  let a := Fintype.card G
  let t := Fintype.card B
  let R := t+L+2
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ha : (0:ℝ) < a := by
    have hL : 0 < Real.log (t:ℝ) := by linarith
    exact lt_of_lt_of_le (by positivity) hlo
  have hn : (0:ℝ) < (a:ℝ)+t := by positivity
  have hRt : ((R:ℕ):ℝ) ≤ (t:ℝ)+(a:ℝ)/50+2 := by dsimp [R]; push_cast; linarith
  have he := central_mode_log_count a t R (by exact_mod_cast ht) hlog hlo hhi
    (by positivity) hRt
  have hN := MO357489.LargeDefect.central_log_total a t ht0 ha.le hlog hhi
  have hLA := (Real.log_le_log ha (show (a:ℝ) ≤ (a:ℝ)+t by linarith)).trans hN
  have hC : 12*(t:ℝ)*Real.log ((a:ℝ)+t) ≤ (22/3)*(a:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ 12*(t:ℝ) by positivity)
    linarith
  have hT' : (t:ℝ)*Real.log t ≤ (5/9)*(a:ℝ) := by linarith
  have hA' := mul_le_mul_of_nonneg_left hN ha.le
  have haL := mul_le_mul_of_nonneg_left hlog ha.le
  have hLA' : (11/10)*Real.log t ≤ (a:ℝ) := by
    have hT : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have hL : 0 ≤ Real.log (t:ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_right hT hL
    linarith
  let E := (R:ℝ)*a*Real.log (((t:ℝ)+2)/t) +
    ((a:ℝ)-R)*a*Real.log (((t:ℝ)-4)/t) + (t:ℝ)*Real.log ((a:ℝ)+t) +
    Real.log a + (12*(t:ℝ))*Real.log ((a:ℝ)+t) +
    (a:ℝ)*Real.log ((a:ℝ)+t) + (t:ℝ)*Real.log t
  have hE : E ≤ -5*(a:ℝ)*Real.log t := by dsimp [E]; linarith
  have hcount : (Nat.card {f : Core G B // ∃ g, BadAnchor g L f} : ℝ) ≤
      (a:ℝ)*(((t:ℝ)+2)^(R*a)*((t:ℝ)-4)^((a-R)*a)*((a:ℝ)+t)^t) := by
    have h := some_bad_anchor_count (G := G) (B := B) L ht hR
    change _ ≤ a*((t+2)^(R*a)*(t-4)^((a-R)*a)*(a+t)^t) at h
    have hv : (Nat.card {f : Core G B // ∃ g, BadAnchor g L f} : ℝ) ≤
      (↑(a*((t+2)^(R*a)*(t-4)^((a-R)*a)*(a+t)^t)) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub (show 4 ≤ t by omega)] at hv
    exact hv
  have hA : (a.factorial : ℝ) ≤ ((a:ℝ)+t)^a := by
    have h : (a.factorial : ℝ) ≤ (a:ℝ)^a := by exact_mod_cast Nat.factorial_le_pow a
    exact h.trans (pow_le_pow_left₀ ha.le (by linarith : (a:ℝ) ≤ (a:ℝ)+t) _)
  have hT : (t.factorial : ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
  have hhR : R ≤ a := hR
  have ht4 : (4:ℝ) < t := by exact_mod_cast (show 4 < t by omega)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hcount
       (show 0 ≤ ((a:ℝ)+t)^(12*t) by positivity)) hA (by positivity)
       (by positivity)) hT (by positivity) (by positivity))
    (inv_nonneg.mpr (show 0 ≤ (t:ℝ)^(a*a) by positivity))
  have heq :
      ((a:ℝ)*(((t:ℝ)+2)^(R*a)*((t:ℝ)-4)^((a-R)*a)*((a:ℝ)+t)^t)) *
      ((a:ℝ)+t)^(12*t) * ((a:ℝ)+t)^a * (t:ℝ)^t * ((t:ℝ)^(a*a))⁻¹ = Real.exp E := by
    have hA : (R:ℝ)*a = ((R*a : ℕ) : ℝ) := by push_cast <;> rfl
    have hB : ((a:ℝ)-R)*a = (((a-R)*a : ℕ) : ℝ) := by push_cast [Nat.cast_sub hhR] <;> rfl
    have hT : 12*(t:ℝ) = ((12*t : ℕ) : ℝ) := by push_cast <;> rfl
    have hratio1 : (0:ℝ) < ((t:ℝ)+2)/t := by positivity
    have hratio2 : (0:ℝ) < ((t:ℝ)-4)/t := div_pos (by linarith) ht0
    dsimp [E]
    rw [hA,hB,hT]
    simp only [Real.exp_add,Real.exp_nat_mul,Real.exp_log hratio1,Real.exp_log hratio2,
      Real.exp_log hn,Real.exp_log ht0,Real.exp_log ha]
    rw [div_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv]
    have hh : a*a = R*a+(a-R)*a := by rw [← Nat.add_mul,Nat.add_sub_of_le hhR]
    rw [hh,pow_add,mul_inv_rev]
    ring
  change _ * ((a:ℝ)+t)^(12*t) * (a.factorial : ℝ) * (t.factorial : ℝ) / (t:ℝ)^(a*a) ≤ _
  rw [div_eq_mul_inv]
  exact (hmul.trans_eq heq).trans (Real.exp_le_exp.mpr hE)
end MO357489.Mode
namespace MO357489.Compressible
def flipTag {q : ℕ} : Tag q → Tag q
  | .inl x => .inl x
  | .inr b => .inr (!b)
theorem flipTag_involution {q : ℕ} : Function.Involutive (@flipTag q) := by
  intro x
  cases x with
  | inl x => rfl
  | inr b => cases b <;> rfl
def transpose {G : Type} {q : ℕ} : ((G×G) → Tag q) ≃ ((G×G) → Tag q) where
  toFun f i := flipTag (f (i.2,i.1))
  invFun f i := flipTag (f (i.2,i.1))
  left_inv f := by funext i; exact flipTag_involution _
  right_inv f := by funext i; exact flipTag_involution _
theorem decode_transpose {G B : Type} {q : ℕ} (d : Fin q ↪ B)
    (f : (G×G) → Tag q) (x y : G) :
    decode d (x,y) (transpose f (x,y)) = decode d (y,x) (f (y,x)) := by
  change decode d (x,y) (flipTag (f (y,x))) = _
  cases f (y,x) with
  | inl b => rfl
  | inr b => cases b <;> rfl
abbrev HasAlphabetColumn {G B : Type} [Fintype G] [DecidableEq G] {q : ℕ}
    (d : Fin q ↪ B) (k b : ℕ) (f : G × G → Tag q) (x : G) : Prop :=
  HasAlphabetRow d k b (transpose f) x
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem alphabet_columns_rows_equinumerous {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    {q : ℕ} (d : Fin q ↪ B) (r k b : ℕ) :
    Nat.card {f : G × G → Tag q // r ≤ (Finset.univ.filter (HasAlphabetColumn d k b f)).card} =
    Nat.card {f : G × G → Tag q // r ≤ (Finset.univ.filter (HasAlphabetRow d k b f)).card} := by
  classical
  apply Nat.card_congr
  refine ⟨fun x => ⟨transpose x.val, x.property⟩, fun x => ⟨transpose x.val, ?_⟩,
    ?_,?_⟩
  · change r ≤ (Finset.univ.filter (HasAlphabetRow d k b (transpose (transpose x.val)))).card
    rw [show transpose (transpose x.val) = x.val by funext i; exact flipTag_involution _]
    exact x.property
  · intro x
    apply Subtype.ext
    funext i
    exact flipTag_involution _
  · intro x
    apply Subtype.ext
    funext i
    exact flipTag_involution _
end MO357489.Compressible
namespace MO357489.Mode
def flipTag {B : Type} : Tag B → Tag B
  | .inl x => .inl x
  | .inr b => .inr (!b)
theorem flipTag_involution {B : Type} : Function.Involutive (@flipTag B) := by
  intro x
  cases x with
  | inl x => rfl
  | inr b => cases b <;> rfl
def transpose {G B : Type} : Core G B ≃ Core G B where
  toFun f i := flipTag (f (i.2,i.1))
  invFun f i := flipTag (f (i.2,i.1))
  left_inv f := by funext i; exact flipTag_involution _
  right_inv f := by funext i; exact flipTag_involution _
theorem decode_transpose {G B : Type} (f : Core G B) (x y : G) :
    decode (x,y) (transpose f (x,y)) = decode (y,x) (f (y,x)) := by
  change decode (x,y) (flipTag (f (y,x))) = _
  cases f (y,x) with
  | inl b => rfl
  | inr b => cases b <;> rfl
abbrev BadRightAnchor {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (g : G) (L : ℕ) (f : Core G B) : Prop := BadAnchor g L (transpose f)
theorem right_mode_rows_equinumerous {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (L : ℕ) :
    Nat.card {f : Core G B // ∃ g, BadRightAnchor g L f} =
      Nat.card {f : Core G B // ∃ g, BadAnchor g L f} := by
  apply Nat.card_congr
  refine ⟨fun x => ⟨transpose x.val,x.property⟩,fun x => ⟨transpose x.val,?_⟩,?_,?_⟩
  · change ∃ g, BadAnchor g L (transpose (transpose x.val))
    rw [show transpose (transpose x.val) = x.val by funext i; exact flipTag_involution _]
    exact x.property
  · intro x
    apply Subtype.ext
    funext i
    exact flipTag_involution _
  · intro x
    apply Subtype.ext
    funext i
    exact flipTag_involution _
end MO357489.Mode
namespace MO357489.Compressible
open scoped BigOperators
def liftTag {B : Type} {q : ℕ} (d : Fin q ↪ B) : Tag q → Mode.Tag B
  | .inl x => .inl (d x)
  | .inr b => .inr b
def liftCore {G B : Type} {q : ℕ} (d : Fin q ↪ B) (f : (G×G) → Tag q) : Mode.Core G B :=
  fun i => liftTag d (f i)
theorem decode_lift {G B : Type} {q : ℕ} (d : Fin q ↪ B) (i : G×G) (s : Tag q) :
    Mode.decode i (liftTag d s) = decode d i s := by
  cases s with
  | inl x => rfl
  | inr b => cases b <;> rfl
theorem lift_transpose {G B : Type} {q : ℕ} (d : Fin q ↪ B) (f : (G×G) → Tag q) :
    liftCore d (transpose f) = Mode.transpose (liftCore d f) := by
  funext i
  change liftTag d (flipTag (f (i.2,i.1))) = Mode.flipTag (liftTag d (f (i.2,i.1)))
  cases f (i.2,i.1) <;> rfl
theorem small_image_of_not_mode_defect {G B : Type} [Fintype B] [DecidableEq G] [DecidableEq B]
    (v : B → G ⊕ B) (ht : 6 ≤ Fintype.card B) (h : ¬ Mode.ModeDefectSix v) :
    ((Finset.univ : Finset B).image v).card ≤ 6 := by
  classical
  obtain ⟨z,hz⟩ := not_forall.mp h
  push_neg at hz
  let N := (Finset.univ : Finset B).filter (fun x => v x ≠ z)
  have hc : N.card = Fintype.card B - Nat.card {b : B // v b = z} := by
    let P : B → Prop := fun b => v b = z
    have hcompl := Fintype.card_subtype_compl P
    have he : Fintype.card {b : B // ¬ P b} = N.card := by
      rw [← Fintype.card_coe N]
      exact Fintype.card_congr ⟨fun x => ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩,
        fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩,fun _ => rfl,fun _ => rfl⟩
    rw [he] at hcompl
    rw [Nat.card_eq_fintype_card]
    exact hcompl
  have hin : (Finset.univ : Finset B).image v ⊆ insert z (N.image v) := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    by_cases h : v i = z
    · exact h ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
  have hf := Finset.card_le_card hin
  have ha := Finset.card_insert_le z (N.image v)
  have hi : (N.image v).card ≤ N.card := Finset.card_image_le
  omega
theorem light_has_small_action {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (f : (G×G) → Tag q) (L : ℕ)
    (m : (G⊕B) → (G⊕B) → (G⊕B))
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hCore : ∀ x y, m (.inl x) (.inl y) = decode d (x,y) (f (x,y)))
    (ht : 6 ≤ Fintype.card B) (hNo : ∀ g, ¬ Mode.BadAnchor g L (liftCore d f))
    (x : G) (hx : (Mode.RightSites x (fun z => liftCore d f (x,z))).card ≤ L) :
    ((Finset.univ : Finset B).image (fun b => m (.inl x) (.inr b))).card ≤ 6 := by
  apply small_image_of_not_mode_defect _ ht
  intro h
  apply hNo x
  refine ⟨hx,fun b => m (.inl x) (.inr b), h, (fun _ => rfl),m,assoc,?_,fun _ => rfl⟩
  intro i j
  rw [hCore, liftCore, decode_lift]
end MO357489.Compressible
namespace MO357489.Compressible
open scoped BigOperators
theorem finite_alphabet_cover {S : Type} [DecidableEq S] (D : Finset S) (n : ℕ)
    (d₀ : S) (h : D.card ≤ n) : ∃ A : Fin n → S, ∀ x ∈ D, ∃ c, A c = x := by
  classical
  let e := Fintype.equivFin (↥D)
  let A (c : Fin n) : S := if hc : c.val < Fintype.card (↥D) then
    (e.symm ⟨c.val,hc⟩).val else d₀
  refine ⟨A,?_⟩
  intro x hx
  let z := e ⟨x,hx⟩
  let c : Fin n := Fin.castLE (show Fintype.card (↥D) ≤ n by rwa [Fintype.card_coe]) z
  refine ⟨c,?_⟩
  change (if hc : c.val < Fintype.card (↥D) then (e.symm ⟨c.val,hc⟩).val else d₀) = x
  rw [dif_pos (show c.val < Fintype.card (↥D) from z.isLt)]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
theorem left_marker_compresses_row {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (f : (G×G) → Tag q) (k L : ℕ)
    (m : (G⊕B) → (G⊕B) → (G⊕B))
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hCore : ∀ x y, m (.inl x) (.inl y) = decode d (x,y) (f (x,y)))
    (x y : G) (mark : m (.inl x) (.inl y) = Sum.inl x)
    (hx : ((Finset.univ : Finset B).image (fun b => m (.inl x) (.inr b))).card ≤ 6)
    (hy : (Mode.RightSites y (fun z => liftCore d f (y,z))).card ≤ L)
    (hk : k+1+L+1 ≤ Fintype.card G) :
    HasAlphabetRow d k 7 f x := by
  classical
  let V := ((Finset.univ : Finset B).image (fun b => m (.inl x) (.inr b)))
  let D := insert (Sum.inl x) V
  have hD : D.card ≤ 7 := (Finset.card_insert_le _ _).trans (by dsimp [V]; omega)
  obtain ⟨A,hA⟩ := finite_alphabet_cover D 7 (.inl x) hD
  let S := Mode.RightSites y (fun z => liftCore d f (y,z))
  let U := (Finset.univ : Finset G) \ insert y S
  have hU : k+1 ≤ U.card := by
    have hh := Finset.card_insert_le y S
    dsimp [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    change S.card ≤ L at hy
    omega
  unfold HasAlphabetRow
  refine ⟨A,hU.trans (Finset.card_le_card ?_)⟩
  intro z hz
  have hn := (Finset.mem_sdiff.mp hz).2
  have hzy : z ≠ y := fun e => hn (Finset.mem_insert.mpr (Or.inl e))
  have hzn : z ∉ S := fun h => hn (Finset.mem_insert_of_mem h)
  have hright : m (.inl y) (.inl z) ≠ Sum.inl z := by
    intro h
    apply hzn
    unfold S Mode.RightSites
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzy,by
      change Mode.decode (y,z) (liftTag d (f (y,z))) = Sum.inl z
      rw [decode_lift,← hCore]
      exact h⟩
  have rel : m (.inl x) (.inl z) = m (.inl x) (m (.inl y) (.inl z)) := by
    rw [← assoc,mark]
  have hd : m (.inl x) (.inl z) ∈ D := by
    have hh := hCore y z
    cases hz' : f (y,z) with
    | inl c =>
      rw [hz'] at hh
      rw [rel,hh]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d c,Finset.mem_univ _,rfl⟩)
    | inr b =>
      cases b
      · rw [hz'] at hh
        change m (.inl y) (.inl z) = Sum.inl y at hh
        rw [rel,hh,mark]
        exact Finset.mem_insert_self _ _
      · rw [hz'] at hh
        exact False.elim (hright hh)
  letI : DecidableEq B := Classical.decEq _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA _ ((hCore x z) ▸ hd)⟩
end MO357489.Compressible
namespace MO357489.Compressible
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
def HeavyRows {G B : Type} [Fintype G] [DecidableEq G] [DecidableEq B] {q : ℕ}
    (d : Fin q ↪ B) (f : G×G → Tag q) (L : ℕ) : Finset G :=
  Finset.univ.filter (fun x => L < (Mode.RightSites x (fun z => liftCore d f (x,z))).card)
noncomputable def AlphabetRows {G B : Type} [Fintype G] [DecidableEq G] {q : ℕ}
    (d : Fin q ↪ B) (f : G×G → Tag q) (k : ℕ) : Finset G :=
  Finset.univ.filter (HasAlphabetRow d k 7 f)
theorem marker_left_supported {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (f : (G×G) → Tag q) (k L : ℕ)
    (m : (G⊕B) → (G⊕B) → (G⊕B))
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hCore : ∀ x y, m (.inl x) (.inl y) = decode d (x,y) (f (x,y)))
    (ht : 6 ≤ Fintype.card B) (hk : k+1+L+1 ≤ Fintype.card G)
    (hNo : ∀ g, ¬ Mode.BadAnchor g L (liftCore d f))
    (x y : G) (mark : m (.inl x) (.inl y) = Sum.inl x) :
    x ∈ HeavyRows d f L ∨ y ∈ HeavyRows d f L ∨ x ∈ AlphabetRows d f k := by
  classical
  by_cases hx : x ∈ HeavyRows d f L
  · exact Or.inl hx
  by_cases hy : y ∈ HeavyRows d f L
  · exact Or.inr (Or.inl hy)
  have hlight (z : G) (hz : z ∉ HeavyRows d f L) :
      (Mode.RightSites z (fun w => liftCore d f (z,w))).card ≤ L := by
    apply Nat.le_of_not_gt
    intro hh
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  right; right
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    left_marker_compresses_row d f k L m assoc hCore x y mark
      (light_has_small_action d f L m assoc hCore ht hNo x (hlight x hx)) (hlight y hy) hk⟩
theorem bounded_support_816 {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (f : (G×G) → Tag q) (k L : ℕ)
    (m : (G⊕B) → (G⊕B) → (G⊕B))
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hCore : ∀ x y, m (.inl x) (.inl y) = decode d (x,y) (f (x,y)))
    (ht : 6 ≤ Fintype.card B) (hk : k+1+L+1 ≤ Fintype.card G)
    (hNoLeft : ∀ g, ¬ Mode.BadAnchor g L (liftCore d f))
    (hNoRight : ∀ g, ¬ Mode.BadRightAnchor g L (liftCore d f))
    (hHL : (HeavyRows d f L).card < 400)
    (hHR : (HeavyRows d (transpose f) L).card < 400)
    (hCL : (AlphabetRows d f k).card < 10)
    (hCR : (AlphabetRows d (transpose f) k).card < 10) :
    ∃ W : Finset G, W.card ≤ 816 ∧
      ∀ (x y : G) (tag : Bool), f (x,y) = Sum.inr tag →
        x ∈ W ∨ y ∈ W ∨ x = y := by
  let HL := HeavyRows d f L
  let HR := HeavyRows d (transpose f) L
  let CL := AlphabetRows d f k
  let CR := AlphabetRows d (transpose f) k
  let W := (HL ∪ HR) ∪ (CL ∪ CR)
  have hW : W.card ≤ 816 := by
    have h1 := Finset.card_union_le HL HR
    have h2 := Finset.card_union_le CL CR
    have h3 := Finset.card_union_le (HL ∪ HR) (CL ∪ CR)
    change W.card ≤ _ at h3
    change HL.card < 400 at hHL
    change HR.card < 400 at hHR
    change CL.card < 10 at hCL
    change CR.card < 10 at hCR
    omega
  have inHL {x} (h : x ∈ HL) : x ∈ W := Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have inHR {x} (h : x ∈ HR) : x ∈ W := Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have inCL {x} (h : x ∈ CL) : x ∈ W := Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have inCR {x} (h : x ∈ CR) : x ∈ W := Finset.mem_union_right _ (Finset.mem_union_right _ h)
  refine ⟨W,hW,?_⟩
  intro x y tag htag
  cases tag
  · have mark : m (.inl x) (.inl y) = Sum.inl x := by rw [hCore,htag]; rfl
    rcases marker_left_supported d f k L m assoc hCore ht hk hNoLeft x y mark with h | h | h
    · exact Or.inl (inHL h)
    · exact Or.inr (Or.inl (inHL h))
    · exact Or.inl (inCL h)
  · let M (x y : G⊕B) := m y x
    have aM : ∀ x y z, M (M x y) z = M x (M y z) :=
      fun x y z => (assoc z y x).symm
    have cM : ∀ x y, M (.inl x) (.inl y) = decode d (x,y) (transpose f (x,y)) := by
      intro x y
      exact (hCore y x).trans (decode_transpose d f x y).symm
    have noM : ∀ g, ¬ Mode.BadAnchor g L (liftCore d (transpose f)) := by
      rw [lift_transpose]
      exact hNoRight
    have mark : M (.inl y) (.inl x) = Sum.inl y := by
      change m (.inl x) (.inl y) = _
      rw [hCore,htag]; rfl
    rcases marker_left_supported d (transpose f) k L M aM cM ht hk noM y x mark with h | h | h
    · exact Or.inr (Or.inl (inHR h))
    · exact Or.inl (inHR h)
    · exact Or.inr (Or.inl (inCR h))
end MO357489.Compressible
namespace MO357489.Compressible
def carrierEmbedding {G B : Type} {q : ℕ} (d : Fin q ↪ B) : Fin q ⊕ G ↪ G ⊕ B :=
  ⟨Sum.elim (fun c => Sum.inr (d c)) Sum.inl, by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (d.injective (Sum.inr.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj h)⟩
def encodeSupported {G : Type} [DecidableEq G] {q : ℕ} (W : Finset G) (i : G×G)
    (tag : Tag q) (h : ∀ b, tag = Sum.inr b → FreeCore.eligible W i = true) :
    FreeCore.Cell q W i := by
  cases tag with
  | inl c => exact ⟨c.val,by have hh := c.isLt; change _ < q + _; omega⟩
  | inr b =>
    have hh := h b rfl
    exact ⟨q + (if b then 1 else 0),by
      change _ < q + if FreeCore.eligible W i then 2 else 0
      cases b <;> simp [hh]⟩
theorem encodeSupported_value {G B : Type} [DecidableEq G] {q : ℕ}
    (d : Fin q ↪ B) (W : Finset G) (i : G×G) (tag : Tag q)
    (h : ∀ b, tag = Sum.inr b → FreeCore.eligible W i = true) :
    carrierEmbedding d (FreeCore.value q W i (encodeSupported W i tag h)) = decode d i tag := by
  cases tag with
  | inl c =>
    simp [encodeSupported, FreeCore.value, carrierEmbedding, decode] <;> rfl
  | inr b =>
    cases b <;> simp [encodeSupported, FreeCore.value, carrierEmbedding, decode] <;> rfl
theorem section5_actual_core {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (f : (G×G) → Tag q) (k L : ℕ)
    (m : (G⊕B) → (G⊕B) → (G⊕B))
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hCore : ∀ x y, m (.inl x) (.inl y) = decode d (x,y) (f (x,y)))
    (ht : 6 ≤ Fintype.card B) (hk : k+1+L+1 ≤ Fintype.card G)
    (hNoLeft : ∀ g, ¬ Mode.BadAnchor g L (liftCore d f))
    (hNoRight : ∀ g, ¬ Mode.BadRightAnchor g L (liftCore d f))
    (hHL : (HeavyRows d f L).card < 400)
    (hHR : (HeavyRows d (transpose f) L).card < 400)
    (hCL : (AlphabetRows d f k).card < 10)
    (hCR : (AlphabetRows d (transpose f) k).card < 10) :
    ∃ (W : Finset G) (F : ∀ i, FreeCore.Cell q W i), W.card ≤ 816 ∧
      ∀ x y, m (.inl x) (.inl y) =
        carrierEmbedding d (FreeCore.value q W (x,y) (F (x,y))) := by
  obtain ⟨W,hW,hSupport⟩ := bounded_support_816 d f k L m assoc hCore ht hk hNoLeft hNoRight hHL hHR hCL hCR
  have he (i : G×G) (b : Bool) (hb : f i = Sum.inr b) : FreeCore.eligible W i = true :=
    decide_eq_true (hSupport i.1 i.2 b hb)
  refine ⟨W,fun i => encodeSupported W i (f i) (he i),hW,?_⟩
  intro x y
  exact (hCore x y).trans (encodeSupported_value d W (x,y) (f (x,y)) (he (x,y))).symm
end MO357489.Compressible
namespace MO357489.Compressible
theorem compressible_normalized_budget (a t q : ℝ) (ht : 0 < t) (hq : 0 ≤ q)
    (hqt : q ≤ t) (hlog : 500 ≤ Real.log t)
    (hlo : (9/5)*t*Real.log t ≤ a) (hhi : a ≤ (11/5)*t*Real.log t) :
    -9*a*Real.log t + a*a*Real.log ((q+2)/t) +
      12*t*Real.log (a+t) + a*Real.log (a+t) + t*Real.log t ≤ -3*a*Real.log t := by
  have hLt : 0 < Real.log t := by linarith
  have hp : 0 < a := lt_of_lt_of_le (by positivity) hlo
  have hN := MO357489.LargeDefect.central_log_total a t ht hp.le hlog hhi
  have he := Real.log_le_sub_one_of_pos (show 0 < (q+2)/t by positivity)
  have hf : (q+2)/t - 1 ≤ 2/t := by
    rw [sub_le_iff_le_add, ← div_self ht.ne', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have hE := mul_le_mul_of_nonneg_left (he.trans hf) (show 0 ≤ a*a by positivity)
  have hG : a*a*(2/t) ≤ (22/5)*a*Real.log t := by
    have hh : a/t ≤ (11/5)*Real.log t := (div_le_iff₀ ht).2 (by linarith)
    have hh := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*a by positivity)
    ring_nf at hh ⊢
    linarith
  have hC : 12*t*Real.log (a+t) ≤ (22/3)*a := by
    have hs := mul_le_mul_of_nonneg_left hN (show 0 ≤ 12*t by positivity)
    linarith
  have hA := mul_le_mul_of_nonneg_left hN hp.le
  have hT : t*Real.log t ≤ (5/9)*a := by linarith
  have hL := mul_le_mul_of_nonneg_left hlog hp.le
  linarith
end MO357489.Compressible
namespace MO357489.Compressible
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem compressible_rows_normalized {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    {q : ℕ} (d : Fin q ↪ B) (k : ℕ)
    (ht : 1 < Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ))
    (hq : Fintype.card B ≤ q+2) (hq' : q ≤ Fintype.card B)
    (hk : k ≤ Fintype.card G)
    (hlarge : (49/50)*(Fintype.card G : ℝ) ≤ (k:ℝ)+2) :
    (Nat.card {f : G×G → Tag q // 10 ≤ (Finset.univ.filter (HasAlphabetRow d k 7 f)).card} : ℝ) *
      (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
      Real.exp (-3*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let C := {f : G×G → Tag q // 10 ≤ (Finset.univ.filter (HasAlphabetRow d k 7 f)).card}
  letI : Fintype C := Fintype.ofFinite _
  have hd := ten_compressible_rows_central_density d k ht hlog hlo hhi hq hk hlarge (hCount := inferInstance)
  have hden : (Nat.card C : ℝ) ≤
      Real.exp (-9*(a:ℝ)*Real.log t)*((q:ℝ)+2)^(a*a) := by
    rw [Nat.card_eq_fintype_card]
    exact (div_le_iff₀ (by positivity)).mp hd
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn : (0:ℝ) < (a:ℝ)+t := by positivity
  have hratio : (0:ℝ) < ((q:ℝ)+2)/(t:ℝ) := by positivity
  have hA : (a.factorial : ℝ) ≤ ((a:ℝ)+t)^a := by
    have h : (a.factorial : ℝ) ≤ (a:ℝ)^a := by exact_mod_cast Nat.factorial_le_pow a
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith : (a:ℝ) ≤ (a:ℝ)+t) _)
  have hT : (t.factorial : ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hden
       (show 0 ≤ ((a:ℝ)+t)^(12*t) by positivity)) hA (by positivity)
       (by positivity)) hT (by positivity) (by positivity))
    (inv_nonneg.mpr (show 0 ≤ (t:ℝ)^(a*a) by positivity))
  let E := -9*(a:ℝ)*Real.log t + (a:ℝ)*a*Real.log (((q:ℝ)+2)/(t:ℝ)) +
      12*(t:ℝ)*Real.log ((a:ℝ)+t) + (a:ℝ)*Real.log ((a:ℝ)+t) + (t:ℝ)*Real.log t
  have heq :
      (Real.exp (-9*(a:ℝ)*Real.log t)*((q:ℝ)+2)^(a*a)) *
      ((a:ℝ)+t)^(12*t) * ((a:ℝ)+t)^a * (t:ℝ)^t * ((t:ℝ)^(a*a))⁻¹ = Real.exp E := by
    dsimp [E]
    rw [show (a:ℝ)*a = ((a*a:ℕ):ℝ) by push_cast <;> rfl,
      show 12*(t:ℝ) = ((12*t:ℕ):ℝ) by push_cast <;> rfl]
    simp only [Real.exp_add,Real.exp_nat_mul,Real.exp_log hratio,Real.exp_log hn,Real.exp_log ht0]
    rw [div_pow,div_eq_mul_inv]
    ring
  change (Nat.card C : ℝ) * ((a:ℝ)+t)^(12*t) * (a.factorial : ℝ) *
    (t.factorial : ℝ) / (t:ℝ)^(a*a) ≤ _
  rw [div_eq_mul_inv]
  exact (hm.trans_eq heq).trans (Real.exp_le_exp.mpr
    (compressible_normalized_budget a t q ht0 (by positivity) (by exact_mod_cast hq') hlog hlo hhi))
theorem compressible_columns_normalized {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    {q : ℕ} (d : Fin q ↪ B) (k : ℕ)
    (ht : 1 < Fintype.card B)
    (hlog : 500 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ))
    (hq : Fintype.card B ≤ q+2) (hq' : q ≤ Fintype.card B)
    (hk : k ≤ Fintype.card G)
    (hlarge : (49/50)*(Fintype.card G : ℝ) ≤ (k:ℝ)+2) :
    (Nat.card {f : G×G → Tag q // 10 ≤ (Finset.univ.filter (HasAlphabetColumn d k 7 f)).card} : ℝ) *
      (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
      Real.exp (-3*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  rw [alphabet_columns_rows_equinumerous d 10 k 7]
  exact compressible_rows_normalized d k ht hlog hlo hhi hq hq' hk hlarge
end MO357489.Compressible
namespace MO357489.Compressible
theorem section4_integer_thresholds (a : ℕ) (ha : 3 ≤ a) :
    ∃ L k : ℕ, 50*L < a ∧ a ≤ 50*(L+1) ∧
      k+1+L+1 = a ∧ k ≤ a ∧ (49/50)*(a:ℝ) ≤ (k:ℝ)+2 := by
  let L := (a-1)/50
  let k := a-L-2
  have h1 : 50*L < a := by
    have h := Nat.mod_add_div (a-1) 50
    dsimp [L]
    omega
  have h2 : a ≤ 50*(L+1) := by
    have hx := Nat.mod_lt (a-1) (by decide : 0 < 50)
    have h := Nat.mod_add_div (a-1) 50
    dsimp [L]
    omega
  have h3 : k+1+L+1 = a := by
    dsimp [k]
    omega
  have h4 : 49*a ≤ 50*(k+2) := by omega
  have h5 : (49:ℝ)*a ≤ (50:ℝ)*((k:ℝ)+2) := by exact_mod_cast h4
  exact ⟨L,k,h1,h2,h3,by dsimp [k]; omega,by linarith⟩
end MO357489.Compressible
namespace MO357489.Compressible
theorem actual_heavy_rows_yield_witness {G B : Type} [Fintype G] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (f : G×G → Tag q) (L r : ℕ)
    (h : r ≤ (HeavyRows d f L).card) :
    ∃ w : Fin r → HeavyLine G (L+1), heavyFits w (fun i => flipTag (f i)) := by
  classical
  obtain ⟨R,hR,hr⟩ := Finset.exists_subset_card_eq h
  let E : Fin r ≃ ↥R := (Fin.castOrderIso ((Fintype.card_coe R).trans hr).symm).toEquiv.trans (Fintype.equivFin _).symm
  have row (i : Fin r) :
      ∃ T : Sites G (L+1), ∀ z ∈ T.val, f ((E i).val,z) = Sum.inr true := by
    let x := (E i).val
    have hx : x ∈ HeavyRows d f L := hR (E i).property
    have hcard := (Finset.mem_filter.mp hx).2
    obtain ⟨T,hT,hTcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨⟨T,by simp [Finset.mem_powersetCard,hTcard]⟩,?_⟩
    intro z hz
    have hz0 := (Finset.mem_filter.mp (hT hz)).2
    have he : decode d (x,z) (f (x,z)) = Sum.inl z := by
      exact (decode_lift d (x,z) (f (x,z))).symm.trans hz0.2
    cases hs : f (x,z) with
    | inl c =>
      rw [hs] at he
      cases he
    | inr b =>
      cases b
      · rw [hs] at he
        exact False.elim (hz0.1 (Sum.inl.inj he).symm)
      · rfl
  choose T hT using row
  let w (i : Fin r) : HeavyLine G (L+1) := ((false,(E i).val),T i)
  refine ⟨w, ?_, ?_⟩
  · intro i j hh
    apply E.injective
    apply Subtype.ext
    exact congrArg Prod.snd hh
  · intro i z hz
    change flipTag (f ((E i).val,z)) = Sum.inr false
    rw [hT i z hz]
    rfl
end MO357489.Compressible
namespace MO357489.Compressible
theorem actual_heavy_rows_count {G B : Type} [Fintype G] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (L r : ℕ) :
    Nat.card {f : G×G → Tag q // r ≤ (HeavyRows d f L).card} ≤
      (2*Fintype.card G*(Fintype.card G).choose (L+1))^r *
        (q+2)^(Fintype.card G*Fintype.card G-r*(L+1)) := by
  classical
  let C := {f : G×G → Tag q // r ≤ (HeavyRows d f L).card}
  let D := {f : G×G → Tag q // ∃ w : Fin r → HeavyLine G (L+1), heavyFits w f}
  let F (f : C) : D := ⟨fun i => flipTag (f.val i), actual_heavy_rows_yield_witness d f.val L r f.property⟩
  have hinj : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext i
    have he := congrArg (fun x : D => flipTag (x.val i)) h
    exact (flipTag_involution _).symm.trans (he.trans (flipTag_involution _))
  letI : Fintype D := Fintype.ofFinite _
  refine (Nat.card_le_card_of_injective F hinj).trans ?_
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using (heavy_tagged_core_count (G := G) (B := Fin q) r (L+1))
theorem heavy_columns_rows_equinumerous {G B : Type} [Fintype G] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (L r : ℕ) :
    Nat.card {f : G×G → Tag q // r ≤ (HeavyRows d (transpose f) L).card} =
    Nat.card {f : G×G → Tag q // r ≤ (HeavyRows d f L).card} := by
  apply Nat.card_congr
  refine ⟨fun x => ⟨transpose x.val,x.property⟩,fun x => ⟨transpose x.val,?_⟩,?_,?_⟩
  · change r ≤ (HeavyRows d (transpose (transpose x.val)) L).card
    rw [show transpose (transpose x.val) = x.val by funext i; exact flipTag_involution _]
    exact x.property
  · intro x
    apply Subtype.ext
    funext i
    exact flipTag_involution _
  · intro x
    apply Subtype.ext
    funext i
    exact flipTag_involution _
end MO357489.Compressible
namespace MO357489.Compressible
set_option maxRecDepth 4096 in
theorem actual_heavy_rows_normalized {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (L : ℕ)
    (ht : 1 ≤ Fintype.card B)
    (hlog : 1000 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ))
    (hq : q ≤ Fintype.card B)
    (hL : 50*L < Fintype.card G) (hL' : Fintype.card G ≤ 50*(L+1)) :
    (Nat.card {f : G×G → Tag q // 400 ≤ (HeavyRows d f L).card} : ℝ) *
      (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
      Real.exp (-(1 : ℝ)*(Fintype.card G : ℝ)*Real.log (Fintype.card B : ℝ)) := by
  let a := Fintype.card G
  let t := Fintype.card B
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ha0 : 400 ≤ a := by
    have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
    have hl := mul_le_mul_of_nonneg_right ht1 (show 0 ≤ Real.log (t:ℝ) by linarith)
    exact_mod_cast (show (400:ℝ) ≤ a by linarith)
  have ha : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hn : (0:ℝ) < (a:ℝ)+t := by positivity
  have hcollar : (a:ℝ)/t ≤ (11/5)*Real.log (t:ℝ) := (div_le_iff₀ ht0).2 (by linarith)
  have hfit : 400*(L+1) ≤ a*a := Nat.mul_le_mul ha0 (by omega)
  have hU := actual_heavy_rows_count (G := G) d L 400
  have hU' : (Nat.card {f : G×G → Tag q // 400 ≤ (HeavyRows d f L).card} : ℝ) ≤
    (2*(a:ℝ)*(a.choose (L+1):ℝ))^400 * ((q:ℝ)+2)^(a*a-400*(L+1)) := by exact_mod_cast hU
  have hF : (Nat.card {f : G×G → Tag q // 400 ≤ (HeavyRows d f L).card} : ℝ) ≤
      (t:ℝ)^(a*a)*Real.exp (-(18/5)*(a:ℝ)*Real.log t+1200*(a:ℝ)) := by
    refine hU'.trans ((show (2*(a:ℝ)*(a.choose (L+1):ℝ))^400 * ((q:ℝ)+2)^(a*a-400*(L+1)) ≤
      (2*(a:ℝ)*2^a)^400*((t:ℝ)+2)^(a*a-400*(L+1)) by
        have h1 : (a.choose (L+1):ℝ) ≤ (2:ℝ)^a := by exact_mod_cast Nat.choose_le_two_pow a (L+1)
        have h2 : (q:ℝ) ≤ t := by exact_mod_cast hq
        apply mul_le_mul
        · exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) ha.le)) 400
        · exact pow_le_pow_left₀ (by positivity) (by linarith) _
        · exact pow_nonneg (by positivity) _
        · exact pow_nonneg (by positivity) 400).trans (heavy_log_relative_bound a (L+1) t (by omega) ht hL' hfit hcollar))
  have hA : (a.factorial : ℝ) ≤ ((a:ℝ)+t)^a := by
    have h : (a.factorial : ℝ) ≤ (a:ℝ)^a := by exact_mod_cast Nat.factorial_le_pow a
    exact h.trans (pow_le_pow_left₀ ha.le (by linarith : (a:ℝ) ≤ (a:ℝ)+t) _)
  have hT : (t.factorial : ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hF
       (show 0 ≤ ((a:ℝ)+t)^(12*t) by positivity)) hA (by positivity)
       (by positivity)) hT (by positivity) (by positivity))
    (inv_nonneg.mpr (show 0 ≤ (t:ℝ)^(a*a) by positivity))
  let E := -(18/5)*(a:ℝ)*Real.log t+1200*(a:ℝ)+
    12*(t:ℝ)*Real.log ((a:ℝ)+t)+(a:ℝ)*Real.log ((a:ℝ)+t)+(t:ℝ)*Real.log t
  have hE : E ≤ -(1:ℝ)*(a:ℝ)*Real.log t := by
    have hN := MO357489.LargeDefect.central_log_total a t ht0 ha.le (by linarith) hhi
    have hC : 12*(t:ℝ)*Real.log ((a:ℝ)+t) ≤ (22/3)*(a:ℝ) := by
      have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ 12*(t:ℝ) by positivity)
      linarith
    have hT' : (t:ℝ)*Real.log t ≤ (5/9)*(a:ℝ) := by linarith
    have hA' := mul_le_mul_of_nonneg_left hN ha.le
    have haL := mul_le_mul_of_nonneg_left hlog ha.le
    dsimp [E]
    linarith
  have heq :
      ((t:ℝ)^(a*a)*Real.exp (-(18/5)*(a:ℝ)*Real.log t+1200*(a:ℝ))) *
      ((a:ℝ)+t)^(12*t) * ((a:ℝ)+t)^a * (t:ℝ)^t * ((t:ℝ)^(a*a))⁻¹ = Real.exp E := by
    dsimp [E]
    rw [show 12*(t:ℝ) = ((12*t:ℕ):ℝ) by push_cast <;> rfl]
    simp only [Real.exp_add,Real.exp_nat_mul,Real.exp_log hn,Real.exp_log ht0]
    field_simp
  change _ * ((a:ℝ)+t)^(12*t) * (a.factorial : ℝ) *
    (t.factorial : ℝ) / (t:ℝ)^(a*a) ≤ _
  rw [div_eq_mul_inv]
  exact (hm.trans_eq heq).trans (Real.exp_le_exp.mpr hE)
end MO357489.Compressible
namespace MO357489.Compressible
def Section4Event {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (L k : ℕ) (q : ℕ) (d : Fin q ↪ B) (f : G×G → Tag q) : Prop :=
  (400 ≤ (HeavyRows d f L).card ∨ 400 ≤ (HeavyRows d (transpose f) L).card) ∨
  ((10 ≤ (AlphabetRows d f k).card ∨ 10 ≤ (AlphabetRows d (transpose f) k).card) ∨
   ((∃ g, Mode.BadAnchor g L (liftCore d f)) ∨ ∃ g, Mode.BadRightAnchor g L (liftCore d f)))
theorem liftTag_injective {B : Type} {q : ℕ} (d : Fin q ↪ B) :
    Function.Injective (liftTag d) := by
  intro a b h
  cases a <;> cases b
  · exact congrArg Sum.inl (d.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)
theorem liftCore_injective {G B : Type} {q : ℕ} (d : Fin q ↪ B) :
    Function.Injective (liftCore (G := G) d) := by
  intro f h e
  funext i
  exact liftTag_injective d (congrFun e i)
theorem mode_lift_card_le {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (L : ℕ) :
    Nat.card {f : G×G → Tag q // ∃ g, Mode.BadAnchor g L (liftCore d f)} ≤
      Nat.card {f : Mode.Core G B // ∃ g, Mode.BadAnchor g L f} := by
  exact Nat.card_le_card_of_injective (fun f => ⟨liftCore d f.val,f.property⟩) (by
    intro x y h
    exact Subtype.ext (liftCore_injective d (congrArg Subtype.val h)))
theorem mode_right_lift_card_le {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    {q : ℕ} (d : Fin q ↪ B) (L : ℕ) :
    Nat.card {f : G×G → Tag q // ∃ g, Mode.BadRightAnchor g L (liftCore d f)} ≤
      Nat.card {f : Mode.Core G B // ∃ g, Mode.BadAnchor g L f} := by
  rw [← Mode.right_mode_rows_equinumerous L (G := G) (B := B)]
  exact Nat.card_le_card_of_injective (fun f => ⟨liftCore d f.val,f.property⟩) (by
    intro x y h
    exact Subtype.ext (liftCore_injective d (congrArg Subtype.val h)))
theorem card_or_le {A : Type} [Finite A] (p q : A → Prop) :
    Nat.card {x : A // p x ∨ q x} ≤ Nat.card {x : A // p x}+Nat.card {x : A // q x} := by
  classical
  let f (x : {x : A // p x ∨ q x}) : {x : A // p x} ⊕ {x : A // q x} :=
    if h : p x.val then .inl ⟨x.val,h⟩ else .inr ⟨x.val,x.property.resolve_left h⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have he (x : {x : A // p x ∨ q x}) : Sum.elim Subtype.val Subtype.val (f x) = x.val := by
      dsimp [f]; split <;> rfl
    exact (he a).symm.trans ((congrArg (Sum.elim Subtype.val Subtype.val) h).trans (he b))
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f hf
theorem normalized_mono {G B : Type} [Fintype G] [Fintype B] {c c' : ℕ} (h : c ≤ c') :
    (c:ℝ)*(Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
      ((Fintype.card G).factorial : ℝ)*((Fintype.card B).factorial : ℝ)/
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
    (c':ℝ)*(Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
      ((Fintype.card G).factorial : ℝ)*((Fintype.card B).factorial : ℝ)/
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) := by
  have h' : (c:ℝ) ≤ (c':ℝ) := by exact_mod_cast h
  gcongr
end MO357489.Compressible
namespace MO357489.Compressible
noncomputable def Normalize (G B : Type) [Fintype G] [Fintype B] (c : ℕ) : ℝ :=
  (c:ℝ)*(Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B) *
      ((Fintype.card G).factorial : ℝ)*((Fintype.card B).factorial : ℝ)/
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G)
theorem normalize_or {G B A : Type} [Fintype G] [Fintype B] [Finite A] (p q : A → Prop)
    (u v : ℝ) (hp : Normalize G B (Nat.card {f : A // p f}) ≤ u)
    (hq : Normalize G B (Nat.card {f : A // q f}) ≤ v) :
    Normalize G B (Nat.card {f : A // p f ∨ q f}) ≤ u+v := by
  apply (normalized_mono (G := G) (B := B) (card_or_le p q)).trans
  unfold Normalize at hp hq
  push_cast
  rw [add_mul,add_mul,add_mul,add_div]
  exact add_le_add hp hq
theorem section4_fixed_palette_normalized {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B]
    (L k q : ℕ) (d : Fin q ↪ B)
    (ht : 400 ≤ Fintype.card B)
    (hlog : 1000 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ))
    (hL : 50*L < Fintype.card G) (hL' : Fintype.card G ≤ 50*(L+1))
    (hk : k ≤ Fintype.card G) (hlarge : (49/50)*(Fintype.card G : ℝ) ≤ (k:ℝ)+2)
    (hq : q ≤ Fintype.card B) (hq' : Fintype.card B ≤ q+2) :
    Normalize G B (Nat.card {f : G×G → Tag q // Section4Event L k q d f}) ≤
      6 * Real.exp (-(1:ℝ)*(Fintype.card G:ℝ)*Real.log (Fintype.card B:ℝ)) := by
  let a := Fintype.card G
  let t := Fintype.card B
  let E := Real.exp (-(1:ℝ)*(a:ℝ)*Real.log t)
  have exp_mono (j : ℝ) (hj : 1 ≤ j) : Real.exp (-j*(a:ℝ)*Real.log t) ≤ E := by
    have hl : 0 ≤ Real.log (t:ℝ) := by linarith
    have hcoef := mul_le_mul_of_nonneg_right hj (show 0 ≤ (a:ℝ)*Real.log t by positivity)
    exact Real.exp_le_exp.mpr (by linarith)
  have p1 : Normalize G B (Nat.card {f : G×G → Tag q // 400 ≤ (HeavyRows d f L).card}) ≤ E :=
    actual_heavy_rows_normalized d L (by omega) hlog hlo hhi hq hL hL'
  have p2 : Normalize G B (Nat.card {f : G×G → Tag q // 400 ≤ (HeavyRows d (transpose f) L).card}) ≤ E := by
    rw [heavy_columns_rows_equinumerous]
    exact p1
  have p3 : Normalize G B (Nat.card {f : G×G → Tag q // 10 ≤ (AlphabetRows d f k).card}) ≤ E :=
    (compressible_rows_normalized d k (by omega) (by linarith) hlo hhi hq' hq hk hlarge).trans
      (exp_mono 3 (by norm_num))
  have p4 : Normalize G B (Nat.card {f : G×G → Tag q // 10 ≤ (AlphabetRows d (transpose f) k).card}) ≤ E :=
    (compressible_columns_normalized d k (by omega) (by linarith) hlo hhi hq' hq hk hlarge).trans
      (exp_mono 3 (by norm_num))
  have hmode : Normalize G B (Nat.card {f : Mode.Core G B // ∃ g, Mode.BadAnchor g L f}) ≤ E := by
    have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have ht0 : (0:ℝ) < t := by linarith
    have hh := mul_le_mul_of_nonneg_left hlog ht0.le
    have haT : (1800:ℝ)*t ≤ a := by linarith
    have hLr : 50*(L:ℝ) ≤ a := by exact_mod_cast (show 50*L ≤ a by omega)
    have hR : t+L+2 ≤ a := by
      exact_mod_cast (show (t:ℝ)+(L:ℝ)+2 ≤ a by linarith)
    exact (Mode.some_bad_anchor_central_normalized L (by omega) (by linarith) hlo hhi
      (by linarith) hR).trans (exp_mono 5 (by norm_num))
  have p5 : Normalize G B (Nat.card {f : G×G → Tag q // ∃ g, Mode.BadAnchor g L (liftCore d f)}) ≤ E :=
    (normalized_mono (mode_lift_card_le d L)).trans hmode
  have p6 : Normalize G B (Nat.card {f : G×G → Tag q // ∃ g, Mode.BadRightAnchor g L (liftCore d f)}) ≤ E :=
    (normalized_mono (mode_right_lift_card_le d L)).trans hmode
  have h := normalize_or _ _ _ _ (normalize_or _ _ _ _ p1 p2)
    (normalize_or _ _ _ _ (normalize_or _ _ _ _ p3 p4) (normalize_or _ _ _ _ p5 p6))
  exact h.trans_eq (by ring)
end MO357489.Compressible
namespace MO357489.Transport
theorem section4_labelled_total {G B : Type} [Fintype G] [Fintype B] [Nonempty G]
    [DecidableEq G] [DecidableEq B] (L k : ℕ)
    (ht : 400 ≤ Fintype.card B)
    (hlog : 1000 ≤ Real.log (Fintype.card B : ℝ))
    (hlo : (9/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G : ℝ) ≤ (11/5)*(Fintype.card B : ℝ)*Real.log (Fintype.card B : ℝ))
    (hL : 50*L < Fintype.card G) (hL' : Fintype.card G ≤ 50*(L+1))
    (hk : k ≤ Fintype.card G) (hlarge : (49/50)*(Fintype.card G : ℝ) ≤ (k:ℝ)+2) :
    (Nat.card {m : Op G B // EventOps (Compressible.Section4Event L k) m} : ℝ) *
      ((Fintype.card G).factorial : ℝ) * ((Fintype.card B).factorial : ℝ) /
      (Fintype.card B : ℝ)^(Fintype.card G*Fintype.card G) ≤
        Real.exp (-(1/2)*(Fintype.card G:ℝ)*Real.log (Fintype.card B:ℝ)) := by
  let a := Fintype.card G
  let t := Fintype.card B
  let E := Real.exp (-(1:ℝ)*(a:ℝ)*Real.log t)
  have h := event_ops_normalized_sum (Compressible.Section4Event L k) (6*E) (by dsimp [E]; positivity)
    (fun q hq hq' d => Compressible.section4_fixed_palette_normalized L k q d ht hlog hlo hhi hL hL' hk hlarge hq hq')
  apply h.trans
  have he : (36:ℝ)*(2:ℝ)^t *(6*E) =
      Real.exp (Real.log 216+(t:ℝ)*Real.log 2 - (a:ℝ)*Real.log t) := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<216),Real.exp_log (by norm_num : (0:ℝ)<2)]
    dsimp [E]
    ring
  rw [he]
  apply Real.exp_le_exp.mpr
  have h216 : Real.log 216 ≤ 215 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<216 by norm_num)
    norm_num at h
    exact h
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hTT : (400:ℝ) ≤ t := by exact_mod_cast ht
  have hL1 := mul_le_mul_of_nonneg_left hlog ht0.le
  have hL2 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (a:ℝ) by positivity)
  have h2t := mul_le_mul_of_nonneg_left h2 ht0.le
  linarith
end MO357489.Transport
namespace MO357489.Transport
theorem section4_residual_to_section5 {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (m : Op G B) (h : Valid m) (L k : ℕ)
    (ht : 6 ≤ Fintype.card B) (hk : k+1+L+1 ≤ Fintype.card G)
    (hδ : opDefect m h ≤ 11) (hq : Fintype.card B ≤ (imagePalette m).card+2)
    (hn : ¬ EventOps (Compressible.Section4Event L k) m) :
    ∃ (W : Finset G) (F : ∀ i, FreeCore.Cell (imagePalette m).card W i),
      W.card ≤ 816 ∧ ∀ x y, m (.inl x) (.inl y) =
        Compressible.carrierEmbedding (LargeDefect.paletteEmbedding (paletteChoiceOf (imagePalette m)))
          (FreeCore.value (imagePalette m).card W (x,y) (F (x,y))) := by
  let q := (imagePalette m).card
  let d := LargeDefect.paletteEmbedding (paletteChoiceOf (imagePalette m))
  let f := (productTagEquiv q) (opCore m h)
  have he : ¬ Compressible.Section4Event L k q d f :=
    fun hh => hn ⟨h,hδ,hq,hh⟩
  have hm (x y : G) : m (.inl x) (.inl y) = Compressible.decode d (x,y) (f (x,y)) := by
    change _ = decodeTag d x y (tagEquiv q (opCore m h x y))
    exact ((tagEquiv_decodes d x y _).trans (opCore_decodes m h x y)).symm
  have hf1 : (Compressible.HeavyRows d f L).card < 400 :=
    lt_of_not_ge (fun hh => he (Or.inl (Or.inl hh)))
  have hf2 : (Compressible.HeavyRows d (Compressible.transpose f) L).card < 400 :=
    lt_of_not_ge (fun hh => he (Or.inl (Or.inr hh)))
  have hf3 : (Compressible.AlphabetRows d f k).card < 10 :=
    lt_of_not_ge (fun hh => he (Or.inr (Or.inl (Or.inl hh))))
  have hf4 : (Compressible.AlphabetRows d (Compressible.transpose f) k).card < 10 :=
    lt_of_not_ge (fun hh => he (Or.inr (Or.inl (Or.inr hh))))
  exact Compressible.section5_actual_core d f k L m h.1 hm ht hk
    (fun g hh => he (Or.inr (Or.inr (Or.inl ⟨g,hh⟩))))
    (fun g hh => he (Or.inr (Or.inr (Or.inr ⟨g,hh⟩)))) hf1 hf2 hf3 hf4
end MO357489.Transport
namespace MO357489.PermutationOrbits
theorem actual_central_partition {G B : Type} [Fintype G] [Fintype B]
    [Nonempty G] [DecidableEq G] [DecidableEq B] (m : Transport.Op G B)
    (hm : Transport.Valid m) (hn : ¬ TripleConstant m) (L k : ℕ)
    (ht : 6 ≤ Fintype.card B) (hk : k+1+L+1 ≤ Fintype.card G) :
    Transport.Section3Exceptional m ∨
      Transport.EventOps (Compressible.Section4Event L k) m ∨ Remainder m := by
  classical
  by_cases h₃ : Transport.Section3Exceptional m
  · exact Or.inl h₃
  by_cases h₄ : Transport.EventOps (Compressible.Section4Event L k) m
  · exact Or.inr (Or.inl h₄)
  have hd : Transport.opDefect m hm ≤ 11 := by
    by_contra! h
    exact h₃ (Or.inl ⟨hm,h⟩)
  have hq : Fintype.card B ≤ (Transport.imagePalette m).card+2 := by
    by_contra! h
    exact h₃ (Or.inr ⟨hm,hd,h⟩)
  refine Or.inr (Or.inr ⟨hm,hn,op_defect_yields_twelve_cover m hm hd,hq,?_⟩)
  obtain ⟨W,F,hW,hF⟩ := Transport.section4_residual_to_section5 m hm L k ht hk hd hq h₄
  refine ⟨W,hW,?_⟩
  rintro ⟨x,y⟩
  apply (allowed_iff _ _ _ _).mpr
  dsimp only [coreOf]
  rw [hF]
  let q := (Transport.imagePalette m).card
  let v := F (x,y)
  have hv : v.val < q + if FreeCore.eligible W (x,y) then 2 else 0 := v.isLt
  by_cases hc : v.val < q
  · rw [FreeCore.value,dif_pos hc]
    exact Or.inl ⟨_,Transport.paletteEmbedding_mem _ _,rfl⟩
  · have he : FreeCore.eligible W (x,y) = true := by
      by_contra! hn'
      simp [Bool.eq_false_iff.mpr hn'] at hv
      exact hc hv
    have hu : eligible W (x,y) := by simpa [FreeCore.eligible,eligible] using he
    rw [FreeCore.value,dif_neg hc]
    split
    · exact Or.inr ⟨hu,Or.inl rfl⟩
    · exact Or.inr ⟨hu,Or.inr rfl⟩
end MO357489.PermutationOrbits


namespace MO357489.IsomorphismCount
open scoped BigOperators
def Op (S : Type) := S → S → S
def Assoc {S : Type} (m : Op S) : Prop := ∀ x y z, m (m x y) z = m x (m y z)
def Nil {S : Type} (m : Op S) : Prop := ∃ e, ∀ x y z, m (m x y) z = e
def Isomorphic {S : Type} (m n : Op S) : Prop :=
  ∃ e : Equiv.Perm S, ∀ x y, e (m x y) = n (e x) (e y)
def isoSetoid {S : Type} (P : Op S → Prop) : Setoid {m : Op S // P m} where
  r m n := Isomorphic m.val n.val
  iseqv := by
    constructor
    · intro m; exact ⟨Equiv.refl S, fun _ _ => rfl⟩
    · intro m n h
      obtain ⟨e,he⟩ := h
      refine ⟨e.symm,?_⟩
      intro x y
      apply e.injective
      simp only [Equiv.apply_symm_apply,he]
    · intro m n o h k
      obtain ⟨e,he⟩ := h
      obtain ⟨f,hf⟩ := k
      refine ⟨e.trans f,?_⟩
      intro x y
      change f (e (m.val x y)) = o.val (f (e x)) (f (e y))
      rw [he,hf]

abbrev NilClasses (S : Type) := Quotient (isoSetoid (fun m : Op S => Assoc m ∧ Nil m))

def nilOp {G B : Type} (e : B) (f : G×G → B) : Op (G⊕B)
  | .inl x, .inl y => .inr (f (x,y))
  | _, _ => .inr e

theorem nilOp_inr {G B : Type} (e : B) (f : G×G → B) (x y : G⊕B) :
    ∃ b, nilOp e f x y = .inr b := by cases x <;> cases y <;> exact ⟨_,rfl⟩

def nilClass {G B : Type} (e : B) (f : G×G → B) : NilClasses (G⊕B) := by
  refine Quotient.mk _ ⟨nilOp e f, ?_, .inr e, ?_⟩
  · intro x y z
    obtain ⟨u,hu⟩ := nilOp_inr e f x y
    obtain ⟨v,hv⟩ := nilOp_inr e f y z
    rw [hu,hv]
    cases x <;> cases z <;> rfl
  · intro x y z
    obtain ⟨u,hu⟩ := nilOp_inr e f x y
    rw [hu]
    cases z <;> rfl

theorem nil_product_iff {G B : Type} (e : B) (f : G×G → B) (hf : Function.Surjective f)
    (s : G⊕B) : (∃ x y, nilOp e f x y = s) ↔ ∃ b, s = Sum.inr b := by
  constructor
  · rintro ⟨x,y,rfl⟩
    exact nilOp_inr e f x y
  · rintro ⟨b,rfl⟩
    obtain ⟨⟨x,y⟩,h⟩ := hf b
    exact ⟨.inl x,.inl y,congrArg Sum.inr h⟩

theorem iso_product_iff {S : Type} {m n : Op S} (p : Equiv.Perm S)
    (hp : ∀ x y, p (m x y) = n (p x) (p y)) (s : S) :
    (∃ a b, m a b = s) ↔ ∃ a b, n a b = p s := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨p a,p b,(hp a b).symm⟩
  · rintro ⟨a,b,h⟩
    refine ⟨p.symm a,p.symm b,p.injective ?_⟩
    rw [hp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,h]

theorem nil_iso_parts {G B : Type} (e : B) (f g : G×G → B) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (p : Equiv.Perm (G⊕B))
    (hp : ∀ x y, p (nilOp e f x y) = nilOp e g (p x) (p y)) :
    ∃ q : Equiv.Perm G, ∃ τ : Equiv.Perm B, Equiv.sumCongr q τ = p := by
  classical
  let R (s : G⊕B) := ∃ b, s = Sum.inr b
  have hR (s : G⊕B) : R (p s) ↔ R s :=
    ((nil_product_iff e g hg (p s)).symm.trans
      ((iso_product_iff p hp s).symm.trans (nil_product_iff e f hf s)))
  have hL (s : G⊕B) : (∃ x : G, s = Sum.inl x) ↔ ¬ R s := by
    cases s <;> simp [R]
  let ER : B ≃ {s : G⊕B // R s} := {
    toFun := fun b => ⟨.inr b,b,rfl⟩
    invFun := fun b => Classical.choose b.property
    left_inv := fun b => (Sum.inr.inj (Classical.choose_spec (show R (Sum.inr b) from ⟨b,rfl⟩))).symm
    right_inv := fun b => Subtype.ext (Classical.choose_spec b.property).symm }
  let EL : G ≃ {s : G⊕B // ¬R s} := {
    toFun := fun a => ⟨.inl a,(hL _).mp ⟨a,rfl⟩⟩
    invFun := fun a => Classical.choose ((hL _).mpr a.property)
    left_inv := fun a => (Sum.inl.inj (Classical.choose_spec ((hL _).mpr
      ((hL (Sum.inl a)).mp ⟨a,rfl⟩)))).symm
    right_inv := fun a => Subtype.ext (Classical.choose_spec ((hL _).mpr a.property)).symm }
  let RR : Equiv.Perm {s : G⊕B // R s} := p.subtypeEquiv (fun s => (hR s).symm)
  let LL : Equiv.Perm {s : G⊕B // ¬R s} := p.subtypeEquiv (fun s => (not_congr (hR s)).symm)
  refine ⟨EL.trans (LL.trans EL.symm), ER.trans (RR.trans ER.symm),?_⟩
  apply Equiv.ext
  intro s
  cases s with
  | inl a =>
    change Sum.inl (EL.symm (LL (EL a))) = p (.inl a)
    exact congrArg Subtype.val (EL.apply_symm_apply (LL (EL a)))
  | inr b =>
    change Sum.inr (ER.symm (RR (ER b))) = p (.inr b)
    exact congrArg Subtype.val (ER.apply_symm_apply (RR (ER b)))
end MO357489.IsomorphismCount

namespace MO357489.IsomorphismCount

def pullOp {S T : Type} (e : S ≃ T) (m : Op T) : Op S :=
  fun x y => e.symm (m (e x) (e y))

@[simp] theorem pullOp_apply {S T : Type} (e : S ≃ T) (m : Op T) (x y : S) :
    e (pullOp e m x y) = m (e x) (e y) := e.apply_symm_apply _

theorem pullOp_assoc {S T : Type} (e : S ≃ T) (m : Op T) (h : Assoc m) :
    Assoc (pullOp e m) := by
  intro x y z
  apply e.injective
  simpa only [pullOp_apply] using h (e x) (e y) (e z)

theorem pullOp_nil_iff {S T : Type} (e : S ≃ T) (m : Op T) :
    Nil (pullOp e m) ↔ Nil m := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨e a,?_⟩
    intro x y z
    simpa only [pullOp_apply,Equiv.apply_symm_apply] using congrArg e (h (e.symm x) (e.symm y) (e.symm z))
  · rintro ⟨a,h⟩
    refine ⟨e.symm a,?_⟩
    intro x y z
    apply e.injective
    simp only [pullOp_apply,Equiv.apply_symm_apply,h]

theorem pullOp_closure_iff {S T : Type} (e : S ≃ T) (m : Op T) (P : T → Prop) :
    GeneratesByClosure (pullOp e m) (P ∘ e) ↔ GeneratesByClosure m P := by
  constructor
  · intro h U hU hP x
    let V (s : S) := U (e s)
    have hv : ClosedFor (pullOp e m) V := by
      intro a b ha hb
      simpa only [V,pullOp_apply] using hU (e a) (e b) ha hb
    simpa [V] using h V hv (fun s hs => hP (e s) hs) (e.symm x)
  · intro h U hU hP x
    let V (s : T) := U (e.symm s)
    have hv : ClosedFor m V := by
      intro a b ha hb
      simpa only [V,pullOp,Equiv.apply_symm_apply] using hU (e.symm a) (e.symm b) ha hb
    have hh (s : T) (hs : P s) : V s := by
      exact hP (e.symm s) (by simpa using hs)
    simpa [V] using h V hv hh (e x)

noncomputable def finsetSplit {S : Type} [Fintype S] [DecidableEq S] (D : Finset S) :
    (↥D ⊕ ↥Dᶜ) ≃ S := {
  toFun := Sum.elim Subtype.val Subtype.val
  invFun := fun s => if h : s ∈ D then .inl ⟨s,h⟩ else .inr ⟨s,Finset.mem_compl.mpr h⟩
  left_inv := by
    rintro (⟨s,hs⟩|⟨s,hs⟩)
    · simp [hs]
    · have h := Finset.mem_compl.mp hs
      simp [h]
  right_inv := by intro s; dsimp only; split <;> rfl }

theorem minimum_generators_exists {S : Type} [Fintype S] [DecidableEq S] (m : Op S) :
    ∃ D : Finset S, GeneratesByClosure m (fun x => x ∈ D) ∧
      ∀ x ∈ D, ¬ GeneratesByClosure m (fun y => y ∈ D ∧ y ≠ x) := by
  classical
  let H := (Finset.univ : Finset (Finset S)).filter
      (fun D => GeneratesByClosure m (fun x => x ∈ D))
  have hH : H.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    intro P hP hG x
    exact hG x (Finset.mem_univ _)⟩⟩
  obtain ⟨D,hD,hmin⟩ := Finset.exists_min_image H Finset.card hH
  refine ⟨D,(Finset.mem_filter.mp hD).2,?_⟩
  intro g hg h
  have he : D.erase g ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa only [Finset.mem_erase, and_comm] using h⟩
  have hh := hmin _ he
  rw [Finset.card_erase_of_mem hg] at hh
  have hp := Finset.card_pos.mpr ⟨g,hg⟩
  omega

theorem realization_of_rank {n : ℕ} (m : Op (Fin n)) (hm : Assoc m) :
    ∃ (t : Fin (n+1)) (e : (Fin (n-t.val) ⊕ Fin t.val) ≃ Fin n),
      Transport.Valid (pullOp e m) := by
  classical
  obtain ⟨D,hD,hE⟩ := minimum_generators_exists m
  have hcard : D.card ≤ n := by simpa using Finset.card_le_univ D
  let t : Fin (n+1) := ⟨n-D.card,by omega⟩
  have ha : Fintype.card (↥D) = n-t.val := by rw [Fintype.card_coe]; simp only [t]; omega
  have ht : Fintype.card (↥Dᶜ) = t.val := by rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
  let eG : Fin (n-t.val) ≃ ↥D := (Fintype.equivFinOfCardEq ha).symm
  let eB : Fin t.val ≃ ↥Dᶜ := (Fintype.equivFinOfCardEq ht).symm
  let e := (Equiv.sumCongr eG eB).trans (finsetSplit D)
  have hfirst (x : (Fin (n-t.val) ⊕ Fin t.val)) : (e x ∈ D) ↔ Transport.Gen x := by
    cases x with
    | inl g => exact ⟨fun _ => ⟨g,rfl⟩,fun _ => (eG g).property⟩
    | inr b =>
        have h := Finset.mem_compl.mp (eB b).property
        simp only [Transport.Gen,reduceCtorEq,exists_false]
        exact ⟨fun hh => h hh,False.elim⟩
  refine ⟨t,e,pullOp_assoc e m hm, ?_, ?_⟩
  · apply GeneratesByClosure.byWords (pullOp_assoc e m hm)
    have h := (pullOp_closure_iff e m (fun x => x ∈ D)).mpr hD
    have he : (fun x => x ∈ D) ∘ e = Transport.Gen := by funext x; exact propext (hfirst x)
    rwa [he] at h
  · intro g h
    apply hE (e (.inl g)) ((hfirst _).mpr ⟨g,rfl⟩)
    apply (pullOp_closure_iff e m (fun y => y ∈ D ∧ y ≠ e (.inl g))).mp
    have he : (fun y => y ∈ D ∧ y ≠ e (.inl g)) ∘ e =
        (fun s => Transport.Gen s ∧ s ≠ Sum.inl g) := by
      funext s
      exact propext (and_congr (hfirst s) (not_congr e.injective.eq_iff))
    rwa [he]
end MO357489.IsomorphismCount

namespace MO357489.IsomorphismCount
open scoped BigOperators
def Products {S : Type} (m : Op S) := {s : S // ∃ x y, m x y = s}

theorem iso_square_count {S : Type} {m n : Op S} (h : Isomorphic m n) :
    Nat.card (Products m) = Nat.card (Products n) := by
  obtain ⟨p,hp⟩ := h
  exact Nat.card_congr (p.subtypeEquiv (iso_product_iff p hp))

noncomputable def squareSize {S : Type} : NilClasses S → ℕ :=
  Quotient.lift (fun m => Nat.card (Products m.val)) (by
    intro m n h
    exact iso_square_count h)

theorem nilClass_squareSize {G B : Type} [Fintype B]
    (e : B) (f : G×G → B) (h : Function.Surjective f) :
    squareSize (nilClass e f) = Fintype.card B := by
  classical
  change Nat.card (Products (nilOp e f)) = Fintype.card B
  let p (s : Products (nilOp e f)) := (nil_product_iff e f h s.val).mp s.property
  let E : Products (nilOp e f) ≃ B := {
    toFun := fun s => Classical.choose (p s)
    invFun := fun b => ⟨.inr b,(nil_product_iff e f h (.inr b)).mpr ⟨b,rfl⟩⟩
    left_inv := fun s => Subtype.ext (Classical.choose_spec (p s)).symm
    right_inv := fun b => (Sum.inr.inj (Classical.choose_spec (p
      ⟨.inr b,(nil_product_iff e f h (.inr b)).mpr ⟨b,rfl⟩⟩))).symm }
  exact (Nat.card_congr E).trans Nat.card_eq_fintype_card


end MO357489.IsomorphismCount

namespace MO357489.IsomorphismCount

theorem pullOp_iso {S T : Type} (e : S ≃ T) {m n : Op T}
    (h : Isomorphic m n) : Isomorphic (pullOp e m) (pullOp e n) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨e.trans (p.trans e.symm),?_⟩
  intro x y
  apply e.injective
  simpa [Equiv.trans_apply, pullOp_apply] using hp (e x) (e y)

theorem pullOp_symm_inverse {S T : Type} (e : S ≃ T) (m : Op T) :
    pullOp e.symm (pullOp e m) = m := by
  funext x y
  change e (e.symm (m (e (e.symm x)) (e (e.symm y)))) = m x y
  simp only [Equiv.apply_symm_apply]

theorem pullOp_iso_iff {S T : Type} (e : S ≃ T) {m n : Op T} :
    Isomorphic (pullOp e m) (pullOp e n) ↔ Isomorphic m n := by
  constructor
  · intro h
    have hc := pullOp_iso e.symm h
    simpa only [pullOp_symm_inverse] using hc
  · exact pullOp_iso e

def pullNilClass {S T : Type} (e : S ≃ T) : NilClasses T ≃ NilClasses S :=
  let V := fun (m : {m : Op T // Assoc m ∧ Nil m}) =>
    (⟨pullOp e m.val,pullOp_assoc e m.val m.property.1,(pullOp_nil_iff e m.val).2 m.property.2⟩ :
      {m : Op S // Assoc m ∧ Nil m})
  let W := fun (m : {m : Op S // Assoc m ∧ Nil m}) =>
    (⟨pullOp e.symm m.val,pullOp_assoc e.symm m.val m.property.1,(pullOp_nil_iff e.symm m.val).2 m.property.2⟩ :
      {m : Op T // Assoc m ∧ Nil m})
  Quotient.congr ⟨V,W,(fun m => Subtype.ext (pullOp_symm_inverse e _)),
    (fun m => Subtype.ext (pullOp_symm_inverse e.symm _))⟩
    (fun m n => (pullOp_iso_iff e).symm)

theorem pullNilClass_squareSize {S T : Type} (e : S ≃ T) (c : NilClasses T) :
    squareSize (pullNilClass e c) = squareSize c := by
  refine Quotient.inductionOn c ?_
  intro m
  change Nat.card (Products (pullOp e m.val)) = Nat.card (Products m.val)
  apply Nat.card_congr
  apply e.subtypeEquiv
  intro x
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨e a,e b,(pullOp_apply e m.val a b).symm.trans (congrArg e h)⟩
  · rintro ⟨a,b,h⟩
    refine ⟨e.symm a,e.symm b,e.injective ?_⟩
    simpa only [pullOp_apply,Equiv.apply_symm_apply] using h

def rankCarrierEquiv {n : ℕ} (t : Fin (n+1)) : (Fin (n-t.val) ⊕ Fin t.val) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel (by omega)))

def AllNonNil (S : Type) := Quotient (isoSetoid (fun m : Op S => Assoc m ∧ ¬ Nil m))

def rankProject {n : ℕ} (t : Fin (n+1))
    (m : {m : Transport.Op (Fin (n-t.val)) (Fin t.val) // Transport.Valid m ∧ ¬Nil m}) :
    AllNonNil (Fin n) :=
  let E := (rankCarrierEquiv t).symm
  Quotient.mk _ ⟨pullOp E m.val, pullOp_assoc E m.val m.property.1.1,
    fun h => m.property.2 ((pullOp_nil_iff E m.val).mp h)⟩

theorem covers_all_non_nil_classes (n : ℕ) : Function.Surjective
    (fun p : Σ t : Fin (n+1), {m : Transport.Op (Fin (n-t.val)) (Fin t.val) // Transport.Valid m ∧ ¬Nil m} =>
      rankProject p.1 p.2) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro m
  obtain ⟨t,e,he⟩ := realization_of_rank m.val m.property.1
  refine ⟨⟨t,pullOp e m.val,he,fun hx => m.property.2 ((pullOp_nil_iff e m.val).1 hx)⟩,?_⟩
  apply Quotient.sound
  change Isomorphic (pullOp (rankCarrierEquiv t).symm (pullOp e m.val)) m.val
  refine ⟨(rankCarrierEquiv t).symm.trans e,?_⟩
  intro x y
  simp only [Equiv.trans_apply,pullOp_apply]
end MO357489.IsomorphismCount


namespace MO357489.IsomorphismCount
open PermutationOrbits
abbrev RankSource {n : ℕ} (t : Fin (n+1)) :=
    {m : Transport.Op (Fin (n-t.val)) (Fin t.val) // Transport.Valid m ∧ ¬Nil m}
abbrev RankImage {n : ℕ} (t : Fin (n+1)) :=
    {c : AllNonNil (Fin n) // ∃ m : RankSource t, rankProject t m = c}
def rankToImage {n : ℕ} (t : Fin (n+1)) (m : RankSource t) : RankImage t :=
    ⟨rankProject t m,m,rfl⟩

theorem rank_project_respects_iso {n : ℕ} (t : Fin (n+1)) (m k : RankSource t)
    (h : Isomorphic m.val k.val) : rankToImage t m = rankToImage t k := by
  apply Subtype.ext
  apply Quotient.sound
  exact pullOp_iso (rankCarrierEquiv t).symm h

theorem rank_image_central_cover {n : ℕ} (t : Fin (n+1))
    [Nonempty (Fin (n-t.val))] (L k : ℕ) (ht : 6 ≤ t.val) (hk : k+1+L+1 ≤ n-t.val) :
    let G := Fin (n-t.val)
    let B := Fin t.val
    let P := Remainder (G := G) (B := B)
    letI := restrictedAction P (remainder_invariant (G := G) (B := B))
    Nat.card (RankImage t) ≤
      Nat.card {m : Transport.Op G B // Transport.Section3Exceptional m} +
       Nat.card {m : Transport.Op G B // Transport.EventOps (Compressible.Section4Event L k) m} +
       Nat.card (MulAction.orbitRel.Quotient (Relabels G B) {m : Transport.Op G B // P m}) := by
  classical
  let G := Fin (n-t.val)
  let B := Fin t.val
  let P := Remainder (G := G) (B := B)
  letI := restrictedAction P (remainder_invariant (G := G) (B := B))
  let X := {m : Transport.Op G B // P m}
  let C := MulAction.orbitRel.Quotient (Relabels G B) X
  let A := {m : RankSource t // Transport.Section3Exceptional m.val}
  let B' := {m : RankSource t // Transport.EventOps (Compressible.Section4Event L k) m.val}
  let fromC (m : X) : RankSource t := ⟨m.val,m.property.1,m.property.2.1⟩
  let fC : C → RankImage t := Quotient.lift (fun m => rankToImage t (fromC m)) (by
    intro m k hr
    have H := (orbit_is_exact_part_isomorphism P (remainder_invariant (G := G) (B := B)) k m).mp hr
    obtain ⟨u,hu⟩ := H
    apply rank_project_respects_iso
    exact ⟨(relabel u).symm, fun x y => by
      apply (relabel u).injective
      simpa only [Equiv.apply_symm_apply] using hu ((relabel u).symm x) ((relabel u).symm y)⟩)
  let F : (A ⊕ B') ⊕ C → RankImage t :=
    Sum.elim (Sum.elim (fun u => rankToImage t u.val) (fun u => rankToImage t u.val)) fC
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨m,hm⟩ := y.property
    have hh := actual_central_partition m.val m.property.1 m.property.2 L k
      (by simpa [B] using ht) (by simpa [G] using hk)
    rcases hh with h|h|h
    · exact ⟨.inl (.inl ⟨m,h⟩),Subtype.ext hm⟩
    · exact ⟨.inl (.inr ⟨m,h⟩),Subtype.ext hm⟩
    · exact ⟨.inr (Quotient.mk _ (⟨m.val,h⟩ : X)),Subtype.ext hm⟩
  letI : Finite C := Finite.of_surjective (fun x : X => Quotient.mk _ x) (by
    intro y; refine Quotient.inductionOn y (fun m => ⟨m,rfl⟩))
  have h := Nat.card_le_card_of_surjective F hF
  rw [Nat.card_sum,Nat.card_sum] at h
  have hA : Nat.card A ≤ Nat.card {m : Transport.Op G B // Transport.Section3Exceptional m} :=
    Nat.card_le_card_of_injective (fun (m : A) => ⟨m.val.val,m.property⟩)
      (fun x y e => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun u : {m : Transport.Op G B // Transport.Section3Exceptional m} => u.val) e)
  have hB : Nat.card B' ≤ Nat.card {m : Transport.Op G B // Transport.EventOps (Compressible.Section4Event L k) m} :=
    Nat.card_le_card_of_injective (fun (m : B') => ⟨m.val.val,m.property⟩)
      (fun x y e => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun u : {m : Transport.Op G B // Transport.EventOps (Compressible.Section4Event L k) m} => u.val) e)
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add hA hB) _)
end MO357489.IsomorphismCount

namespace MO357489.FreeCore
theorem sectional_parameters {G : Type} [Fintype G] [DecidableEq G]
    (W : Finset G) (hW : W.card ≤ 816) (t : ℕ)
    (ht : 400 ≤ t) (hl : 1000 ≤ Real.log (t:ℝ))
    (hlo : (9/5)*(t:ℝ)*Real.log (t:ℝ) ≤ Fintype.card G) :
    let a := Fintype.card G
    ∃ (I P : Finset G) (_ : Disjoint I P) (_ : Disjoint I W) (_ : Disjoint P W),
      P.card = a/4 ∧ I.card + P.card ≤ a ∧
      (67/50:ℝ)*(t:ℝ)*Real.log (t:ℝ) ≤ (I.card:ℝ) ∧
      0 < a/9 ∧ a/9 + a/9 ≤ P.card+1 ∧ a/3+a/4 ≤ I.card+1 ∧
      a/2+a/4 ≤ a+1 ∧ 0 < a/2 ∧
      (a/3)*(a/9) ≤ 2*I.card*P.card ∧
      (a:ℝ)/10 ≤ ((a/9 : ℕ):ℝ) ∧ (a:ℝ)/4 ≤ ((a/3 : ℕ):ℝ) ∧
      (a:ℝ)/5 ≤ ((a/4 : ℕ):ℝ) ∧ (2/5:ℝ)*(a:ℝ) ≤ ((a/2 : ℕ):ℝ) := by
  classical
  let a := Fintype.card G
  have hta : (400:ℝ) ≤ t := by exact_mod_cast ht
  have htm := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 400 by norm_num)
  have htl := mul_le_mul_of_nonneg_right hta (show (0:ℝ) ≤ Real.log (t:ℝ) by linarith)
  have hlarge : 170000 ≤ a := by
    exact_mod_cast (show (170000:ℝ) ≤ a by linarith)
  let U := (Finset.univ : Finset G) \ W
  have hU : U.card = a-W.card := by simp [U,a,Finset.card_sdiff]
  obtain ⟨P,hPU,hP⟩ := Finset.exists_subset_card_eq (show a/4 ≤ U.card by omega)
  have hPW : Disjoint P W := Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp (hPU hx)).2)
  let I := (Finset.univ : Finset G) \ (P∪W)
  have hIP : Disjoint I P := Finset.disjoint_left.mpr
    (fun _ hx hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hp))
  have hIW : Disjoint I W := Finset.disjoint_left.mpr
    (fun _ hx hw => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hw))
  have hI : I.card = a-(P.card+W.card) := by simp [I,a,Finset.card_sdiff,Finset.card_union_of_disjoint hPW]
  have hIR : (149:ℝ)*(a:ℝ) ≤ 200*(I.card:ℝ) := by
    exact_mod_cast (show 149*a ≤ 200*I.card by omega)
  have hmul : (149:ℝ)*((9/5)*(t:ℝ)*Real.log (t:ℝ)) ≤ 149*(a:ℝ) :=
    mul_le_mul_of_nonneg_left hlo (by norm_num)
  have hsign : 0 ≤ (t:ℝ)*Real.log (t:ℝ) := mul_nonneg (by positivity) (by linarith)
  have hRC : (67/50:ℝ)*(t:ℝ)*Real.log (t:ℝ) ≤ (I.card:ℝ) := by
    linarith [hmul,hIR,hsign]
  have hpr : (a/3)*(a/9) ≤ 2*I.card*P.card := by
    calc
      _ ≤ I.card*P.card := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; omega
  have h1 : (a:ℝ) ≤ 10*((a/9 : ℕ):ℝ) := by exact_mod_cast (show a ≤ 10*(a/9) by omega)
  have h2 : (a:ℝ) ≤ 4*((a/3 : ℕ):ℝ) := by exact_mod_cast (show a ≤ 4*(a/3) by omega)
  have h3 : (a:ℝ) ≤ 5*((a/4 : ℕ):ℝ) := by exact_mod_cast (show a ≤ 5*(a/4) by omega)
  have h4 : (2:ℝ)*(a:ℝ) ≤ 5*((a/2 : ℕ):ℝ) := by exact_mod_cast (show 2*a ≤ 5*(a/2) by omega)
  exact ⟨I,P,hIP,hIW,hPW,hP,by omega,hRC,by omega,by omega,by omega,by omega,by omega,hpr,
    by linarith,by linarith,by linarith,by linarith⟩
end MO357489.FreeCore

namespace MO357489.FreeCore
theorem sectional_probability_numeric (a t i p kp j k km kc : ℕ)
    (ht : 400 ≤ t) (hl : 1000 ≤ Real.log (t:ℝ))
    (hlo : (9/5)*(t:ℝ)*Real.log (t:ℝ) ≤ a)
    (hlogn : Real.log ((a:ℝ)+t) ≤ (11/10)*Real.log (t:ℝ))
    (hip : i+p ≤ a)
    (hkp : (a:ℝ)/10 ≤ kp) (hj : (a:ℝ)/4 ≤ j) (hk : (a:ℝ)/10 ≤ k)
    (hm : (a:ℝ)/5 ≤ km) (hc : (2/5:ℝ)*(a:ℝ) ≤ kc) :
      (Real.exp ((p:ℝ)*Real.log 2 - (3/10 : ℝ)*(kp : ℝ)*Real.log (t : ℝ)) +
       (2:ℝ)^(i+p) * 2 * (t : ℝ) * Real.exp (-(j*k : ℝ)/t)) +
      ((2*(a:ℝ)*2^a)*(2/(t : ℝ))^km +
       (2*(a:ℝ)*((t : ℝ)+a)*2^a)*(2/(t : ℝ))^kc)
        ≤ 4*Real.exp (-(1/40)*(a:ℝ)*Real.log (t:ℝ)) := by
  let L := Real.log (t:ℝ)
  let E := -(1/40:ℝ)*(a:ℝ)*L
  have ht4 : (400:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ)<t := by linarith
  have hL : 1000 ≤ L := hl
  have hL0 : 0 ≤ L := by linarith
  have hA : (100:ℝ) ≤ a := by
    have h₁ := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ t by positivity)
    linarith
  have hA0 : (0:ℝ)<a := by linarith
  have hAL := mul_le_mul_of_nonneg_left hL hA0.le
  have h100L := mul_le_mul_of_nonneg_right hA hL0
  have h2 : Real.log (2:ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hip' : (i:ℝ)+(p:ℝ) ≤ a := by exact_mod_cast hip
  have hbP : Real.exp ((p:ℝ)*Real.log 2-(3/10)*(kp:ℝ)*L) ≤ Real.exp E := by
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ p by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hkp hL0
    dsimp [E]; linarith only [h₁,h₂,hip',hAL,show (0:ℝ) ≤ i by positivity]
  have hbR : (2:ℝ)^(i+p)*2*(t:ℝ)*Real.exp (-(j*k:ℝ)/t) ≤ Real.exp E := by
    have hp₁ := pow_pos (show (0:ℝ)<2 by norm_num) (i+p)
    have hp₂ := Real.exp_pos (-(j*k:ℝ)/t)
    apply (Real.log_le_log_iff (mul_pos (mul_pos (mul_pos hp₁ (by norm_num)) ht0) hp₂)
      (Real.exp_pos E)).mp
    rw [Real.log_mul (mul_pos (mul_pos hp₁ (by norm_num)) ht0).ne' hp₂.ne',
      Real.log_mul (mul_pos hp₁ (by norm_num)).ne' ht0.ne',Real.log_mul hp₁.ne' (by norm_num),
      Real.log_pow,Real.log_exp,Real.log_exp]
    push_cast
    have hI : ((i:ℝ)+(p:ℝ))*Real.log 2 ≤ a := by
      have h := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (i:ℝ)+p by positivity)
      linarith only [h,hip']
    have hp : (a:ℝ)^2/40 ≤ (j:ℝ)*(k:ℝ) := by
      have hh := mul_le_mul hj hk (by positivity : 0 ≤ (a:ℝ)/10) (by positivity : 0 ≤ (j:ℝ))
      calc
        _ = ((a:ℝ)/4)*((a:ℝ)/10) := by ring
        _ ≤ _ := hh
    have hT : (9/5:ℝ)*L ≤ (a:ℝ)/t := (le_div_iff₀ ht0).mpr (by simpa [L,mul_comm (t:ℝ),mul_assoc] using hlo)
    have hprod := mul_le_mul_of_nonneg_left hT hA0.le
    have hDiv := div_le_div_of_nonneg_right hp ht0.le
    have he : (9/200:ℝ)*(a:ℝ)*L ≤ ((j:ℝ)*(k:ℝ))/t := by
      calc
        _ ≤ (a:ℝ)^2/40/(t:ℝ) := by
          calc
            _ = (a:ℝ)*((9/5:ℝ)*L)/40 := by ring
            _ ≤ ((a:ℝ)*((a:ℝ)/t))/40 := div_le_div_of_nonneg_right hprod (by norm_num)
            _ = _ := by ring
        _ ≤ _ := hDiv
    change ((i:ℝ)+(p:ℝ))*Real.log 2 + Real.log 2 + L + (-(j*k:ℝ))/t ≤ E
    rw [neg_div]
    dsimp [E]; linarith only [hI,h2,he,hAL,h100L,hL]
  have hla : Real.log (a:ℝ) ≤ (11/10)*L :=
    (Real.log_le_log hA0 (by linarith : (a:ℝ) ≤ (a:ℝ)+t)).trans hlogn
  have hbase : Real.log (2/(t:ℝ)) ≤ 1-L := by
    rw [Real.log_div (by norm_num) ht0.ne']
    linarith only [h2]
  have hpos : (0:ℝ)< 2/(t:ℝ) := by positivity
  have hpa : (0:ℝ)<(2:ℝ)^a := by positivity
  have hbM : (2*(a:ℝ)*2^a)*(2/(t:ℝ))^km ≤ Real.exp E := by
    apply (Real.log_le_log_iff (mul_pos (mul_pos (mul_pos (by norm_num) hA0) hpa) (pow_pos hpos km))
      (Real.exp_pos E)).mp
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) hA0) hpa).ne' (pow_pos hpos km).ne',
      Real.log_mul (mul_pos (by norm_num) hA0).ne' hpa.ne',Real.log_mul (by norm_num) hA0.ne',
      Real.log_pow,Real.log_pow,Real.log_exp]
    have h₁ := mul_le_mul_of_nonneg_left h2 hA0.le
    have h₂ := mul_le_mul_of_nonneg_left hbase (show (0:ℝ) ≤ km by positivity)
    have h₃ := mul_le_mul_of_nonpos_right hm (show 1-L ≤ 0 by linarith)
    dsimp [E]; linarith only [h₁,h₂,h₃,h2,hla,hAL,h100L,hL]
  have hpn : (0:ℝ)< (t:ℝ)+a := by positivity
  have hln : Real.log ((t:ℝ)+a) ≤ (11/10)*L := by simpa only [add_comm] using hlogn
  have hbC : (2*(a:ℝ)*((t:ℝ)+a)*2^a)*(2/(t:ℝ))^kc ≤ Real.exp E := by
    apply (Real.log_le_log_iff (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hA0) hpn) hpa)
      (pow_pos hpos kc)) (Real.exp_pos E)).mp
    rw [Real.log_mul (mul_pos (mul_pos (mul_pos (by norm_num) hA0) hpn) hpa).ne' (pow_pos hpos kc).ne',
      Real.log_mul (mul_pos (mul_pos (by norm_num) hA0) hpn).ne' hpa.ne',
      Real.log_mul (mul_pos (by norm_num) hA0).ne' hpn.ne', Real.log_mul (by norm_num) hA0.ne',
      Real.log_pow,Real.log_pow,Real.log_exp]
    have h₁ := mul_le_mul_of_nonneg_left h2 hA0.le
    have h₂ := mul_le_mul_of_nonneg_left hbase (show (0:ℝ) ≤ kc by positivity)
    have h₃ := mul_le_mul_of_nonpos_right hc (show 1-L ≤ 0 by linarith)
    dsimp [E]; linarith only [h₁,h₂,h₃,h2,hla,hln,hAL,h100L,hL]
  change _ ≤ 4*Real.exp E
  linarith only [hbP,hbR,hbM,hbC]
end MO357489.FreeCore

namespace MO357489.FreeCore
theorem sectional_completion_numeric (a t : ℕ) (ht : 400 ≤ t)
    (hl : 1000 ≤ Real.log (t:ℝ))
    (hlo : (9/5)*(t:ℝ)*Real.log (t:ℝ) ≤ a)
    (hlogn : Real.log ((a:ℝ)+t) ≤ (11/10)*Real.log (t:ℝ)) :
    ((a:ℝ)+1)^816 * (((t:ℝ)^(a*a))*Real.exp (3266*(a:ℝ)/(t:ℝ)) *
      (4*Real.exp (-(1/40)*(a:ℝ)*Real.log (t:ℝ)))) * ((a:ℝ)+t)^(12*t) /
      (t:ℝ)^(a*a) ≤ Real.exp (-(1/100)*(a:ℝ)*Real.log (t:ℝ)) := by
  let L := Real.log (t:ℝ)
  have ht4 : (400:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ)<t := by linarith
  have hL : 1000 ≤ L := hl
  have hL0 : 0 ≤ L := by linarith
  have hT : (1000:ℝ) ≤ t := by
    have h := Real.log_le_sub_one_of_pos ht0
    linarith [hl]
  have hA : (700000:ℝ) ≤ a := by
    have h₁ := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ t by positivity)
    linarith
  have ha0 : (0:ℝ) ≤ a := by positivity
  have hAL := mul_le_mul_of_nonneg_left hL ha0
  have hBigL := mul_le_mul_of_nonneg_right hA hL0
  have hDiv : 3266*(a:ℝ)/(t:ℝ) ≤ 4*(a:ℝ) := by
    apply (div_le_iff₀ ht0).mpr
    have h := mul_le_mul_of_nonneg_left hT ha0
    nlinarith only [h,ha0]
  have h12 : (12*(t:ℝ))*Real.log ((a:ℝ)+t) ≤ (22/3)*(a:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogn (show 0 ≤ 12*(t:ℝ) by positivity)
    linarith only [h,hlo]
  have h1 : Real.log ((a:ℝ)+1) ≤ (11/10)*L :=
    (Real.log_le_log (by positivity) (by linarith : (a:ℝ)+1 ≤ (a:ℝ)+t)).trans hlogn
  have h4 : Real.log (4:ℝ) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    norm_num at h
    exact h
  let A := ((a:ℝ)+1)^816
  let B := Real.exp (3266*(a:ℝ)/(t:ℝ))
  let C := 4*Real.exp (-(1/40)*(a:ℝ)*L)
  let D := ((a:ℝ)+t)^(12*t)
  let T := (t:ℝ)^(a*a)
  change A*(T*B*C)*D/T ≤ _
  have hT' : 0 < T := pow_pos ht0 _
  have he : A*(T*B*C)*D/T = A*B*C*D := by
    field_simp [hT'.ne']
  rw [he]
  have hA' : 0 < A := by dsimp [A]; positivity
  have hB' : 0 < B := Real.exp_pos _
  have hC' : 0 < C := by dsimp [C]; positivity
  have hD' : 0 < D := by dsimp [D]; positivity
  apply (Real.log_le_log_iff (mul_pos (mul_pos (mul_pos hA' hB') hC') hD')
    (Real.exp_pos _)).mp
  rw [Real.log_mul (mul_pos (mul_pos hA' hB') hC').ne' hD'.ne',
    Real.log_mul (mul_pos hA' hB').ne' hC'.ne',Real.log_mul hA'.ne' hB'.ne']
  dsimp [A,B,C,D]
  rw [Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp,
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
  push_cast
  change 816*Real.log ((a:ℝ)+1) + 3266*(a:ℝ)/t +
      (Real.log 4+ (-(1/40))*(a:ℝ)*L) + (12*(t:ℝ))*Real.log ((a:ℝ)+t) ≤ -(1/100)*(a:ℝ)*L
  linarith only [hDiv,h12,h1,h4,hAL,hBigL,hL]
end MO357489.FreeCore

namespace MO357489.PermutationOrbits
theorem full_palette_remainder_bad {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (m : Transport.Op G B) (h : Transport.Valid m) (hn : ¬ TripleConstant m)
    (I P W : Finset G) (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (kp j k km kc : ℕ) (f : FreeCore.FullCore (Fintype.card B) W)
    (hq : 0 < Fintype.card B) (hk : 0 < k) (hp : kp + k ≤ P.card + 1)
    (hj : j + km ≤ I.card + 1) (hc : kc + km ≤ Fintype.card G + 1)
    (hkc : 0 < kc) (hg : 2 ≤ Fintype.card G)
    (e : Fin (Fintype.card B) ≃ B)
    (hf : ∀ x y, m (.inl x) (.inl y) =
      (Equiv.sumComm (Fin (Fintype.card B)) G |>.trans (Equiv.sumCongr (Equiv.refl G) e))
        (FreeCore.value (Fintype.card B) W (x,y) (f (x,y)))) :
    FreeCore.GenericBad I P W hIP hIW hPW (Fintype.card B) kp j k km kc f := by
  classical
  let q := Fintype.card B
  let E : Fin q ⊕ G ≃ G ⊕ B :=
    (Equiv.sumComm (Fin q) G).trans (Equiv.sumCongr (Equiv.refl G) e)
  let M (x y : Fin q ⊕ G) := E.symm (m (E x) (E y))
  let G' (s : Fin q ⊕ G) := ∃ g : G, s = Sum.inr g
  have his (s : Fin q ⊕ G) : G' s ↔ Transport.Gen (E s) := by
    cases s <;> simp [G',Transport.Gen,E]
  have hM (x y : Fin q ⊕ G) : E (M x y) = m (E x) (E y) := E.apply_symm_apply _
  have ha : ∀ x y z, M (M x y) z = M x (M y z) := by
    intro x y z
    apply E.injective
    simp only [hM, h.1]
  have hcore : ∀ x y, M (.inr x) (.inr y) = FreeCore.value q W (x,y) (f (x,y)) := by
    intro x y
    apply E.injective
    rw [hM]
    change m (.inl x) (.inl y) = E (FreeCore.value q W (x,y) (f (x,y)))
    exact hf x y
  have hgen : GeneratesByClosure M G' := by
    intro S hS hs x
    let U (v : G ⊕ B) := S (E.symm v)
    have hc' : ClosedFor m U := by
      intro a b ha hb
      exact (by simpa only [M, Equiv.apply_symm_apply] using hS _ _ ha hb)
    have hu (v : G ⊕ B) (hv : Transport.Gen v) : U v := by
      exact hs _ ((his _).2 (by simpa using hv))
    simpa [U] using h.2.1.byClosure U hc' hu (E x)
  have hess (g : G) : ¬ GeneratesByClosure M (fun s => G' s ∧ s ≠ Sum.inr g) := by
    intro hm
    apply h.2.2 g
    intro S hS hs x
    let U (v : Fin q ⊕ G) := S (E v)
    have hc' : ClosedFor M U := by
      intro a b ha hb
      simpa only [U,hM] using hS (E a) (E b) ha hb
    have hu (v : Fin q ⊕ G) (hv : G' v ∧ v ≠ Sum.inr g) : U v := by
      apply hs
      refine ⟨(his _).1 hv.1, fun he => hv.2 (E.injective he)⟩
    simpa [U] using hm U hc' hu (E.symm x)
  by_contra hbad
  obtain ⟨v,hv⟩ := FreeCore.generic_core_all_colors_triple_constant I P W hIP hIW hPW
    q kp j k km kc f hq hk hp hj hc hkc hg hbad M ha hcore hgen hess
  apply hn
  refine ⟨E v, ?_⟩
  intro x y z
  simpa only [hM, Equiv.apply_symm_apply] using
    congrArg E (hv (E.symm x) (E.symm y) (E.symm z))
end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
open scoped BigOperators
def decodeFull {G B : Type} [DecidableEq G] [Fintype B]
    (W : Finset G) (e : Fin (Fintype.card B) ≃ B) (f : FreeCore.FullCore (Fintype.card B) W) (i : G×G) : G⊕B :=
  (Equiv.sumComm (Fin (Fintype.card B)) G |>.trans (Equiv.sumCongr (Equiv.refl G) e))
    (FreeCore.value (Fintype.card B) W i (f i))

theorem full_palette_fixed_support_bad_count {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G]
    (I P W : Finset G) (hIP : Disjoint I P) (hIW : Disjoint I W) (hPW : Disjoint P W)
    (kp j k km kc : ℕ) (hq : 0 < Fintype.card B) (hk : 0 < k) (hp : kp + k ≤ P.card + 1)
    (hj : j + km ≤ I.card + 1) (hc : kc + km ≤ Fintype.card G + 1)
    (hkc : 0 < kc) (hg : 2 ≤ Fintype.card G) (e : Fin (Fintype.card B) ≃ B) :
    Nat.card {m : Transport.Op G B // Transport.Valid m ∧ ¬TripleConstant m ∧
      TwelveCover (coreOf m) ∧ ∃ f, coreOf m = decodeFull W e f} ≤
      Nat.card {f : FreeCore.FullCore (Fintype.card B) W //
        FreeCore.GenericBad I P W hIP hIW hPW (Fintype.card B) kp j k km kc f} *
      (Fintype.card G+Fintype.card B)^(12*Fintype.card B) := by
  classical
  let A := {f : FreeCore.FullCore (Fintype.card B) W //
        FreeCore.GenericBad I P W hIP hIW hPW (Fintype.card B) kp j k km kc f}
  let C (f : A) := {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = decodeFull W e f.val ∧
      TwelveCover (coreOf m)}
  let X := {m : Transport.Op G B // Transport.Valid m ∧ ¬TripleConstant m ∧
      TwelveCover (coreOf m) ∧ ∃ f, coreOf m = decodeFull W e f}
  let F (m : X) : Σ f : A, C f := by
    let f := Classical.choose m.property.2.2.2
    have hm : coreOf m.val = decodeFull W e f := Classical.choose_spec m.property.2.2.2
    have hb := full_palette_remainder_bad m.val m.property.1 m.property.2.1 I P W hIP hIW hPW
      kp j k km kc f hq hk hp hj hc hkc hg e (fun x y => congrFun hm (x,y))
    exact ⟨⟨f,hb⟩,m.val,m.property.1,hm,m.property.2.2.1⟩
  have hF : Function.Injective F := by
    intro x y h
    exact Subtype.ext (congrArg (fun u : Σ f : A, C f => u.2.val) h)
  letI : Fintype A := Fintype.ofFinite _
  letI (f : A) : Finite (C f) := by dsimp [C]; infer_instance
  have hS := Nat.card_le_card_of_injective F hF
  rw [@Nat.card_sigma A C _ (fun f => inferInstanceAs (Finite (C f)))] at hS
  refine hS.trans ?_
  let Z := (Fintype.card G+Fintype.card B)^(12*Fintype.card B)
  have hC (f : A) : Nat.card (C f) ≤ Z := by
    by_cases h : Nonempty (C f)
    · obtain ⟨m⟩ := h
      have hw : TwelveCover (decodeFull W e f.val) :=
        m.property.2.1 ▸ m.property.2.2
      let T := {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = decodeFull W e f.val}
      let K (x : C f) : T := ⟨x.val,x.property.1,x.property.2.1⟩
      have hK : Function.Injective K := by intro x y h; exact Subtype.ext (congrArg (fun u : T => u.val) h)
      exact (Nat.card_le_card_of_injective K hK).trans (completion_with_twelve_cover _ hw)
    · haveI : IsEmpty (C f) := not_nonempty_iff.mp h
      simp
  calc
    _ ≤ ∑ _ : A, Z := Finset.sum_le_sum (fun f _ => hC f)
    _ = _ := by
      change (∑ _ : A, Z) = Nat.card A * Z
      rw [Nat.card_eq_fintype_card]
      simp [Finset.sum_const, nsmul_eq_mul]
end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
theorem decode_full_exists {G B : Type} [Fintype B] [DecidableEq G]
    (W : Finset G) (e : Fin (Fintype.card B) ≃ B) (f : G×G → G⊕B)
    (hf : ∀ i, (∃ b, f i = Sum.inr b) ∨
        ((i.1 ∈ W ∨ i.2 ∈ W ∨ i.1 = i.2) ∧ (f i = Sum.inl i.1 ∨ f i = Sum.inl i.2))) :
    ∃ c, f = decodeFull W e c := by
  classical
  let q := Fintype.card B
  have hcell (i : G×G) : ∃ v : FreeCore.Cell q W i,
      f i = ((Equiv.sumComm (Fin q) G).trans (Equiv.sumCongr (Equiv.refl G) e))
        (FreeCore.value q W i v) := by
    rcases hf i with ⟨b,hb⟩ | ⟨hw,hx|hy⟩
    · let c := e.symm b
      have hc : c.val < q := c.isLt
      refine ⟨⟨c.val,?_⟩,?_⟩
      · change c.val < q+(if FreeCore.eligible W i then 2 else 0)
        omega
      · rw [hb,FreeCore.value,dif_pos hc]
        change Sum.inr b = Sum.inr (e (e.symm b))
        simp
    · have hw' : FreeCore.eligible W i = true := by simpa [FreeCore.eligible] using hw
      have hfin : q < q + (if FreeCore.eligible W i then 2 else 0) := by simp [hw']
      refine ⟨⟨q,hfin⟩,?_⟩
      rw [hx, FreeCore.value, dif_neg (Nat.lt_irrefl q), if_pos rfl]
      rfl
    · have hw' : FreeCore.eligible W i = true := by simpa [FreeCore.eligible] using hw
      have hfin : q+1 < q + (if FreeCore.eligible W i then 2 else 0) := by simp [hw']
      refine ⟨⟨q+1,hfin⟩,?_⟩
      rw [hy, FreeCore.value, dif_neg (by omega : ¬ q+1 < q), if_neg (by omega : q+1 ≠ q)]
      rfl
  choose c hc using hcell
  exact ⟨c,funext hc⟩
end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
open scoped BigOperators
theorem full_palette_remainder_count_lift {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (hq : 0 < Fintype.card B) (hg : 2 ≤ Fintype.card G) (b : ℕ)
    (hW : ∀ W : Supports (G := G) 816, ∃ (I P : Finset G)
      (hIP : Disjoint I P) (hIW : Disjoint I W.val) (hPW : Disjoint P W.val)
      (kp j k km kc : ℕ), 0 < k ∧ kp + k ≤ P.card + 1 ∧ j + km ≤ I.card + 1 ∧
       kc + km ≤ Fintype.card G + 1 ∧ 0 < kc ∧
       Nat.card {f : FreeCore.FullCore (Fintype.card B) W.val //
       FreeCore.GenericBad I P W.val hIP hIW hPW (Fintype.card B) kp j k km kc f} ≤ b) :
    Nat.card {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card = Fintype.card B}
      ≤ (Fintype.card G+1)^816 * b * (Fintype.card G+Fintype.card B)^(12*Fintype.card B) := by
  classical
  let U := Supports (G := G) 816
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let K (W : U) := {m : Transport.Op G B // Transport.Valid m ∧ ¬ TripleConstant m ∧
      TwelveCover (coreOf m) ∧ ∃ f, coreOf m = decodeFull W.val e f}
  let X := {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card = Fintype.card B}
  let F (m : X) : Σ W : U, K W := by
    have hv := m.property.1.2.2.2.2
    let W := Classical.choose hv
    have hW' := Classical.choose_spec hv
    refine ⟨⟨W,hW'.1⟩,m.val,m.property.1.1,m.property.1.2.1,m.property.1.2.2.1,?_⟩
    apply decode_full_exists
    intro i
    rcases (allowed_iff W (Transport.imagePalette m.val) i _).mp (hW'.2 i) with ⟨z,_,hz⟩ | h
    · exact Or.inl ⟨z,hz⟩
    · exact Or.inr h
  have hf : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    change (F x).2.val = (F y).2.val
    exact congrArg (fun u : Σ W : U, K W => u.2.val) h
  letI : Fintype U := Fintype.ofFinite _
  letI (W : U) : Finite (K W) := by dsimp [K]; infer_instance
  have hs := Nat.card_le_card_of_injective F hf
  rw [@Nat.card_sigma U K _ (fun u => inferInstanceAs (Finite (K u)))] at hs
  refine hs.trans ?_
  let c := (Fintype.card G+Fintype.card B)^(12*Fintype.card B)
  have hK (W : U) : Nat.card (K W) ≤ b*c := by
    obtain ⟨I,P,hIP,hIW,hPW,kp,j,k,km,kc,hk,hp,hj,hc,hkc,hb⟩ := hW W
    exact (full_palette_fixed_support_bad_count I P W.val hIP hIW hPW
      kp j k km kc hq hk hp hj hc hkc hg e).trans (Nat.mul_le_mul_right _ hb)
  calc
    _ ≤ ∑ _ : U, b*c := Finset.sum_le_sum (fun W _ => hK W)
    _ = Nat.card U*(b*c) := by rw [Nat.card_eq_fintype_card]; simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ (supports_card_le 816)
end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
theorem actual_full_palette_remainder {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] (ht : 400 ≤ Fintype.card B)
    (hl : 1000 ≤ Real.log (Fintype.card B:ℝ))
    (hlo : (9/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G:ℝ) ≤ (11/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ)) :
    (Nat.card {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card = Fintype.card B} : ℝ) /
      (Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G) ≤
      Real.exp (-(1/100)*(Fintype.card G:ℝ)*Real.log (Fintype.card B:ℝ)) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let L := Real.log (t:ℝ)
  let T := (t:ℝ)^(a*a)
  let U := T*Real.exp (3266*(a:ℝ)/(t:ℝ))
  let R := 4*Real.exp (-(1/40)*(a:ℝ)*L)
  let b := ⌊U*R⌋₊
  have ht0 : 0 < t := by omega
  have htR : (0:ℝ)<t := by exact_mod_cast ht0
  have hL : 1000 ≤ L := hl
  have ha : 2 ≤ a := by
    have haR : (2:ℝ) ≤ a := by
      have h := mul_le_mul_of_nonneg_left hL htR.le
      have ht4 : (400:ℝ) ≤ t := by exact_mod_cast ht
      linarith
    exact_mod_cast haR
  have hn := LargeDefect.central_log_total (a:ℝ) (t:ℝ) htR (by positivity) (by linarith) hhi
  have hW (W : Supports (G := G) 816) := FreeCore.sectional_parameters W.val W.property t ht hl hlo
  have hN := full_palette_remainder_count_lift (G := G) (B := B) ht0 ha b (by
    intro W
    obtain ⟨I,P,hIP,hIW,hPW,hP,hip,hm,hkk,hpk,hij,hc,hkc,hjk,hk',hj',hkm',hkc'⟩ := hW W
    refine ⟨I,P,hIP,hIW,hPW,a/9,a/3,a/9,a/4,a/2,hkk,hpk,hij,hc,hkc,?_⟩
    let A := {f : FreeCore.FullCore t W.val //
      FreeCore.GenericBad I P W.val hIP hIW hPW t (a/9) (a/3) (a/9) (a/4) (a/2) f}
    letI : Fintype A := Fintype.ofFinite _
    have hh := FreeCore.full_core_bad_probability I P W.val hIP hIW hPW t
      (a/9) (a/3) (a/9) (a/4) (a/2) (hFinal := inferInstanceAs (Fintype A)) ht0
      (by rw [Fintype.card_coe]; omega) (by linarith) (by simpa only [Fintype.card_coe] using hm)
      (by simpa only [Fintype.card_coe] using hjk)
    have hnum := FreeCore.sectional_probability_numeric a t I.card P.card
      (a/9) (a/3) (a/9) (a/4) (a/2) ht hl hlo hn hip hk' hj' hk' hkm' hkc'
    rw [Fintype.card_coe,Fintype.card_coe] at hh
    have hF : (0:ℝ) < Fintype.card (FreeCore.FullCore t W.val) := by
      exact_mod_cast FreeCore.core_card_pos t W.val ht0
    have hA : (Nat.card A:ℝ) ≤ R*(Fintype.card (FreeCore.FullCore t W.val):ℝ) := by
      rw [Nat.card_eq_fintype_card]
      exact (div_le_iff₀ hF).mp (hh.trans hnum)
    have hu : (Fintype.card (FreeCore.FullCore t W.val):ℝ) ≤ U := by
      refine (FreeCore.full_core_alphabet_inflation t W.val ht0).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ htR.le
      have hw : (W.val.card:ℝ) ≤ 816 := by exact_mod_cast W.property
      nlinarith only [mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ a by positivity)]
    apply Nat.le_floor
    rw [mul_comm U R]
    exact hA.trans (mul_le_mul_of_nonneg_left hu (by dsimp [R]; positivity)))
  have hb : (b:ℝ) ≤ U*R := Nat.floor_le (by dsimp [U,T,R]; positivity)
  have hN' : (Nat.card {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card = t}:ℝ) ≤
      ((a:ℝ)+1)^816*(b:ℝ)*((a:ℝ)+t)^(12*t) := by exact_mod_cast hN
  refine (div_le_div_of_nonneg_right (hN'.trans ?_) (by positivity)).trans
    (FreeCore.sectional_completion_numeric a t ht hl hlo hn)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
open scoped BigOperators
theorem missing_palette_fixed_support_count {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B]
    (p : Equiv.Perm G) (τ : Equiv.Perm B) (w : ℕ) (ht : 3 ≤ Fintype.card B) :
    (Nat.card {m : Transport.Op G B // ∃ (W : Finset G) (D : Finset B),
      W.card ≤ w ∧ (Fintype.card B ≤ D.card+2 ∧ D.card < Fintype.card B) ∧ FixedSupported p τ W D m} : ℝ) ≤
      ((Fintype.card G:ℝ)+1)^w*(2:ℝ)^Fintype.card B *
      (((Fintype.card B:ℝ)-1)^(Fintype.card G*Fintype.card G-(Fintype.card G*moved p)/2) *
       (1+2/((Fintype.card B:ℝ)-2))^(2*Fintype.card G*w+Fintype.card G) *
       (Fintype.card G+Fintype.card B : ℝ)^(12*Fintype.card B)) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let U := Supports (G := G) w × {D : Finset B // t ≤ D.card+2 ∧ D.card < t}
  let K (u : U) := {m : Transport.Op G B // FixedSupported p τ u.1.val u.2.val m}
  let Z := {m : Transport.Op G B // ∃ (W : Finset G) (D : Finset B),
      W.card ≤ w ∧ (t ≤ D.card+2 ∧ D.card < t) ∧ FixedSupported p τ W D m}
  let F (z : Z) : Σ u : U, K u :=
    let W := Classical.choose z.property
    let hW := Classical.choose_spec z.property
    let D := Classical.choose hW
    let hd := Classical.choose_spec hW
    ⟨(⟨W,hd.1⟩,⟨D,hd.2.1⟩),z.val,hd.2.2⟩
  have hF : Function.Injective F := by
    intro a b h
    exact Subtype.ext (congrArg (fun v : Σ u : U, K u => v.2.val) h)
  letI : Fintype U := Fintype.ofFinite _
  letI (u : U) : Finite (K u) := by dsimp [K]; infer_instance
  let V := ((t:ℝ)-1)^(a*a-(a*moved p)/2)*(1+2/((t:ℝ)-2))^(2*a*w+a)*((a:ℝ)+t)^(12*t)
  have hV : 0 ≤ V := by
    have ht' : (2:ℝ) < t := by exact_mod_cast (show 2 < t by omega)
    have ht1 : 0 ≤ (t:ℝ)-1 := by linarith
    dsimp [V]
    positivity
  have hK (u : U) : (Nat.card (K u) : ℝ) ≤ V := by
    let W := u.1.val
    let D := u.2.val
    have hD : t ≤ D.card+2  := u.2.property.1
    have hD' : D.card+1 ≤ t := u.2.property.2
    have hW : W.card ≤ w := u.1.property
    have hq : 0 < D.card := by omega
    refine (actual_fixed_supported_bound p τ W D hq).trans ?_
    dsimp [V]
    have ht' : (0:ℝ) < (t:ℝ)-2 := by
      have hh : (2:ℝ) < t := by exact_mod_cast (show 2 < t by omega)
      linarith
    have hx : (t:ℝ)-2 ≤ (D.card:ℝ) := by
      have hh : (t:ℝ) ≤ (D.card:ℝ)+2 := by exact_mod_cast hD
      linarith
    have hq' : (0:ℝ) < D.card := by exact_mod_cast hq
    have hb : 1+2/(D.card:ℝ) ≤ 1+2/((t:ℝ)-2) := by
      have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ht' hx
      linarith
    have hb' : (1:ℝ) ≤ 1+2/((t:ℝ)-2) := by
      have h := div_nonneg (by norm_num : (0:ℝ)≤2) ht'.le
      linarith
    have he : 2*a*W.card+a ≤ 2*a*w+a := Nat.add_le_add_right (Nat.mul_le_mul_left _ hW) _
    have hf : (1+2/(D.card:ℝ))^(2*a*W.card+a) ≤ (1+2/((t:ℝ)-2))^(2*a*w+a) :=
      (pow_le_pow_left₀ (by positivity) hb _).trans (pow_le_pow_right₀ hb' he)
    have hg : (D.card:ℝ)^(a*a-(a*moved p)/2) ≤ ((t:ℝ)-1)^(a*a-(a*moved p)/2) :=
      pow_le_pow_left₀ (by positivity) (by
        have hr : (D.card:ℝ)+1 ≤ t := by exact_mod_cast hD'
        linarith) _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 : 0 ≤ (t:ℝ)-1 := by linarith
    exact mul_le_mul hg hf (by positivity) (pow_nonneg h1 _)
  have hus : Nat.card U ≤ (a+1)^w*2^t := by
    dsimp [U]
    rw [Nat.card_prod]
    apply Nat.mul_le_mul (supports_card_le w)
    refine (Nat.card_le_card_of_injective (fun D : {D : Finset B // t ≤ D.card+2 ∧ D.card < t} => D.val)
      Subtype.val_injective).trans_eq ?_
    rw [Nat.card_eq_fintype_card,Fintype.card_finset]
  have hh : (Nat.card Z : ℝ) ≤ Nat.card (Σ u : U,K u) := by
    exact_mod_cast Nat.card_le_card_of_injective F hF
  rw [@Nat.card_sigma U K _ (fun u => inferInstanceAs (Finite (K u))),Nat.cast_sum] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∑ _ : U, V := Finset.sum_le_sum (fun u _ => hK u)
    _ = (Nat.card U : ℝ)*V := by rw [Nat.card_eq_fintype_card]; simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hus) hV

end MO357489.PermutationOrbits


namespace MO357489.PermutationOrbits
set_option maxHeartbeats 600000 in
theorem missing_palette_normalized (a t : ℕ) (ht : 400 ≤ t)
    (hlog : 1000 ≤ Real.log (t:ℝ))
    (hlo : (9/5)*(t:ℝ)*Real.log (t:ℝ) ≤ a)
    (hhi : (a:ℝ) ≤ (11/5)*(t:ℝ)*Real.log (t:ℝ)) :
    ((a:ℝ)+1)^816*(2:ℝ)^t *
      (((t:ℝ)-1)^(a*a) * (1+2/((t:ℝ)-2))^(2*a*816+a) * ((a:ℝ)+t)^(12*t)) /
      (t:ℝ)^(a*a) ≤ Real.exp (-(1/5)*(a:ℝ)*Real.log (t:ℝ)) := by
  have ht4 : (400:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ)<t := by linarith
  have htd : (0:ℝ)<(t:ℝ)-2 := by linarith
  have ht1 : (1:ℝ) ≤ t := by linarith
  have hL : (0:ℝ) ≤ Real.log (t:ℝ) := by linarith
  have hrat : ((t:ℝ)-1)/(t:ℝ) ≤ Real.exp (-(1/(t:ℝ))) := by
    have h := Real.one_sub_le_exp_neg (1/(t:ℝ))
    convert h using 1
    field_simp
  have hp : ((t:ℝ)-1)^(a*a)/(t:ℝ)^(a*a) ≤
      Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ)) := by
    rw [← div_pow]
    calc
      _ ≤ (Real.exp (-(1/(t:ℝ))))^(a*a) := pow_le_pow_left₀ (by positivity) hrat _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        have hh : (1/3:ℝ)*Real.log (t:ℝ) ≤ (a:ℝ)/(t:ℝ) := by
          apply (le_div_iff₀ ht0).2
          calc
            (1/3:ℝ)*Real.log (t:ℝ)*(t:ℝ) ≤ (9/5)*(t:ℝ)*Real.log (t:ℝ) := by
              rw [mul_comm ((1/3:ℝ)*Real.log (t:ℝ)), ← mul_assoc, mul_comm (t:ℝ) (1/3:ℝ)]
              have hc : (1/3:ℝ) ≤ 9/5 := by norm_num
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht0.le) hL
            _ ≤ a := hlo
        have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (a:ℝ) by positivity)
        calc
          _ = -((a:ℝ)*((a:ℝ)/(t:ℝ))) := by ring
          _ ≤ -((a:ℝ)*((1/3:ℝ)*Real.log (t:ℝ))) := neg_le_neg h
          _ = _ := by ring
  let O : ℝ := ((a:ℝ)+1)^816*(2:ℝ)^t * (1+2/((t:ℝ)-2))^(2*a*816+a) *
      ((a:ℝ)+t)^(12*t)
  have hO : 0 ≤ O := by dsimp [O]; positivity
  have he : (0:ℝ) ≤ Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ)) := by positivity
  have h1 : (1:ℝ) ≤ (t:ℝ)^t := one_le_pow₀ ht1
  have h2 : (1:ℝ) ≤ (a:ℝ)+1 := by linarith
  calc
    _ = O * (((t:ℝ)-1)^(a*a)/(t:ℝ)^(a*a)) := by simp only [O,div_eq_mul_inv]; ac_rfl
    _ ≤ O * Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ)) := mul_le_mul_of_nonneg_left hp hO
    _ ≤ O * (t:ℝ)^t * (((a:ℝ)+1)*Real.exp (-(1/3)*(a:ℝ)*Real.log (t:ℝ))) := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left h1 hO)
          (mul_le_mul_of_nonneg_right h2 he)
          (by simpa only [one_mul] using he) (by positivity : 0 ≤ O*(t:ℝ)^t)
      simpa using h
    _ ≤ _ := orbit_nonidentity_overhead a t ht hlog hlo hhi
end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
theorem actual_missing_palette_remainder {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B]
    (ht : 400 ≤ Fintype.card B)
    (hlog : 1000 ≤ Real.log (Fintype.card B:ℝ))
    (hlo : (9/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G:ℝ) ≤ (11/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ)) :
    (Nat.card {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card < Fintype.card B} : ℝ) /
      (Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G) ≤
      Real.exp (-(1/5)*(Fintype.card G:ℝ)*Real.log (Fintype.card B:ℝ)) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let X := {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card < t}
  let Y := {m : Transport.Op G B // ∃ (W : Finset G) (D : Finset B),
      W.card ≤ 816 ∧ (t ≤ D.card+2 ∧ D.card < t) ∧ FixedSupported 1 1 W D m}
  let F (m : X) : Y := by
    refine ⟨m.val, ?_⟩
    obtain ⟨hv,_,hc,hq,W,hW,hA⟩ := m.property.1
    exact ⟨W,Transport.imagePalette m.val,hW,⟨hq,m.property.2⟩,
      hv,hc,(by intro x y; cases x <;> cases y <;> simp),hA⟩
  have hf : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    change (F x).val = (F y).val
    exact congrArg (fun u : Y => u.val) h
  have hm : moved (1 : Equiv.Perm G) = 0 := by simp [moved]
  have hz := missing_palette_fixed_support_count (G := G) (B := B) 1 1 816 (by omega : 3 ≤ t)
  rw [hm, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at hz
  have hXY : (Nat.card X:ℝ) ≤ Nat.card Y := by
    exact_mod_cast Nat.card_le_card_of_injective F hf
  have hh := hXY.trans hz
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans
    (missing_palette_normalized a t ht hlog hlo hhi)
end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
theorem small_remainder_orbits {G B : Type} [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq B] [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)]
    (ht : 400 ≤ Fintype.card B)
    (hl : 1000 ≤ Real.log (Fintype.card B:ℝ))
    (hlo : (9/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ) ≤ Fintype.card G)
    (hhi : (Fintype.card G:ℝ) ≤ (11/5)*(Fintype.card B:ℝ)*Real.log (Fintype.card B:ℝ)) :
    let P := Remainder (G := G) (B := B)
    letI := restrictedAction P (remainder_invariant (G := G) (B := B))
    (Nat.card (MulAction.orbitRel.Quotient (Relabels G B) {m : Transport.Op G B // P m}) : ℝ) *
      (Fintype.card (Equiv.Perm G):ℝ)*(Fintype.card (Equiv.Perm B):ℝ) /
      (Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G) ≤
      5*Real.exp (-(1/100)*(Fintype.card G:ℝ)*Real.log (Fintype.card B:ℝ)) := by
  classical
  let t := Fintype.card B
  let a := Fintype.card G
  let Q := (t:ℝ)^(a*a)
  let X := {m : Transport.Op G B // Remainder m}
  let X₁ := {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card < t}
  let X₂ := {m : Transport.Op G B // Remainder m ∧ (Transport.imagePalette m).card = t}
  let F (m : X) : X₁ ⊕ X₂ :=
    if h : (Transport.imagePalette m.val).card < t then .inl ⟨m.val,m.property,h⟩
    else .inr ⟨m.val,m.property,le_antisymm (Finset.card_le_univ _) (Nat.le_of_not_gt h)⟩
  let V : X₁ ⊕ X₂ → Transport.Op G B := Sum.elim Subtype.val Subtype.val
  have hF : Function.Injective F := by
    intro m n h
    apply Subtype.ext
    have hv (u : X) : V (F u) = u.val := by dsimp [F]; split <;> rfl
    simpa only [hv] using congrArg V h
  have hN := Nat.card_le_card_of_injective F hF
  rw [Nat.card_sum] at hN
  have hr : (Nat.card X:ℝ)/Q ≤ ((Nat.card X₁:ℝ)+(Nat.card X₂:ℝ))/Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hN) (by positivity)
  rw [add_div] at hr
  have hm := actual_missing_palette_remainder (G := G) (B := B) ht hl hlo hhi
  have hf := actual_full_palette_remainder (G := G) (B := B) ht hl hlo hhi
  let E := Real.exp (-(1/100)*(a:ℝ)*Real.log (t:ℝ))
  let E' := Real.exp (-(1/5)*(a:ℝ)*Real.log (t:ℝ))
  have he : E' ≤ E := by
    apply Real.exp_le_exp.mpr
    have hh : 0 ≤ (a:ℝ)*Real.log (t:ℝ) := mul_nonneg (by positivity) (by linarith)
    linarith only [hh]
  have hR : (Nat.card X:ℝ)/Q ≤ E'+E := hr.trans (add_le_add hm hf)
  refine (remainder_orbits_bound (G := G) (B := B) ht hl hlo hhi).trans ?_
  change 2*(Nat.card X:ℝ)/Q + E' ≤ 5*E
  rw [mul_div_assoc]
  linarith only [hR,he]
end MO357489.PermutationOrbits

namespace MO357489.IsomorphismCount
open scoped BigOperators
theorem nil_class_fibre_bound {G B : Type} [Fintype G] [Fintype B]
    [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)]
    (e : B) (c : NilClasses (G⊕B)) :
    Nat.card {f : G×G → B // Function.Surjective f ∧ nilClass e f = c} ≤
      Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B) := by
  classical
  let X := {f : G×G → B // Function.Surjective f ∧ nilClass e f = c}
  by_cases h : Nonempty X
  · let g := Classical.choice h
    have compat (f : X) :
        ∃ q : Equiv.Perm G, ∃ τ : Equiv.Perm B,
          ∀ x y, (Equiv.sumCongr q τ) (nilOp e f.val x y) =
            nilOp e g.val ((Equiv.sumCongr q τ) x) ((Equiv.sumCongr q τ) y) := by
      have he : nilClass e f.val = nilClass e g.val := f.property.2.trans g.property.2.symm
      have hz := Quotient.exact he
      change Isomorphic (nilOp e f.val) (nilOp e g.val) at hz
      obtain ⟨p,hp⟩ := hz
      obtain ⟨q,τ,hq⟩ := nil_iso_parts e f.val g.val f.property.1 g.property.1 p hp
      exact ⟨q,τ,hq ▸ hp⟩
    let E (f : X) : Equiv.Perm G × Equiv.Perm B :=
      (Classical.choose (compat f),Classical.choose (Classical.choose_spec (compat f)))
    have hE : Function.Injective E := by
      intro f h he
      have hf := Classical.choose_spec (Classical.choose_spec (compat f))
      have hh := Classical.choose_spec (Classical.choose_spec (compat h))
      change ∀ x y, (Equiv.sumCongr (E f).1 (E f).2) (nilOp e f.val x y) =
        nilOp e g.val ((Equiv.sumCongr (E f).1 (E f).2) x) ((Equiv.sumCongr (E f).1 (E f).2) y) at hf
      change ∀ x y, (Equiv.sumCongr (E h).1 (E h).2) (nilOp e h.val x y) =
        nilOp e g.val ((Equiv.sumCongr (E h).1 (E h).2) x) ((Equiv.sumCongr (E h).1 (E h).2) y) at hh
      have HF (x y : G⊕B) := hf x y
      have HH (x y : G⊕B) := hh x y
      apply Subtype.ext
      funext i
      apply Sum.inr.inj
      apply (Equiv.sumCongr (E f).1 (E f).2).injective
      have hu := HF (.inl i.1) (.inl i.2)
      have hv := HH (.inl i.1) (.inl i.2)
      rw [← he] at hv
      change (Equiv.sumCongr (E f).1 (E f).2) (nilOp e f.val (.inl i.1) (.inl i.2)) =
        (Equiv.sumCongr (E f).1 (E f).2) (nilOp e h.val (.inl i.1) (.inl i.2))
      exact hu.trans hv.symm
    have hs := Nat.card_le_card_of_injective E hE
    rw [Nat.card_prod] at hs
    simpa only [Nat.card_eq_fintype_card] using hs
  · haveI : IsEmpty X := not_nonempty_iff.mp h
    change Nat.card X ≤ _
    simp

theorem nil_class_count_from_surjections {G B : Type} [Fintype G] [Fintype B]
    [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)] (e : B) :
    Nat.card {f : G×G → B // Function.Surjective f} ≤
      Nat.card (NilClasses (G⊕B))*Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B) := by
  classical
  let X := {f : G×G → B // Function.Surjective f}
  let Y := NilClasses (G⊕B)
  let C (y : Y) := {f : G×G → B // Function.Surjective f ∧ nilClass e f = y}
  let F (f : X) : Σ y : Y, C y := ⟨nilClass e f.val,f.val,f.property,rfl⟩
  have hF : Function.Injective F := by
    intro f g h
    exact Subtype.ext (congrArg (fun p : Σ y : Y, C y => p.2.val) h)
  let N := {m : Op (G⊕B) // Assoc m ∧ Nil m}
  letI : Finite N := by dsimp [N,Op]; infer_instance
  letI : Finite Y := Finite.of_surjective (fun m : N => Quotient.mk _ m) (by
    intro y
    refine Quotient.inductionOn y (fun m => ⟨m,rfl⟩))
  letI : Fintype Y := Fintype.ofFinite _
  letI (y : Y) : Finite (C y) := by dsimp [C]; infer_instance
  have hs := Nat.card_le_card_of_injective F hF
  rw [@Nat.card_sigma Y C _ (fun u => inferInstanceAs (Finite (C u)))] at hs
  refine hs.trans ?_
  have hf (y : Y) : Nat.card (C y) ≤ Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B) :=
    nil_class_fibre_bound e y
  calc
    _ ≤ ∑ _ : Y, Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B) :=
      Finset.sum_le_sum (fun y _ => hf y)
    _ = _ := by
      change _ = Nat.card Y * _ * _
      rw [Nat.card_eq_fintype_card]
      simp [mul_assoc]
end MO357489.IsomorphismCount

namespace MO357489.IsomorphismCount
open scoped BigOperators
theorem nil_rank_class_count_from_surjections {G B : Type} [Fintype G] [Fintype B]
    [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)] (e : B) :
    Nat.card {f : G×G → B // Function.Surjective f} ≤
      Nat.card {c : NilClasses (G⊕B) // squareSize c = Fintype.card B} *
        Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B) := by
  classical
  let X := {f : G×G → B // Function.Surjective f}
  let Y := {c : NilClasses (G⊕B) // squareSize c = Fintype.card B}
  let C (y : Y) := {f : G×G → B // Function.Surjective f ∧ nilClass e f = y.val}
  let F (f : X) : Σ y : Y, C y :=
    ⟨⟨nilClass e f.val,nilClass_squareSize e f.val f.property⟩,f.val,f.property,rfl⟩
  have hF : Function.Injective F := by
    intro f g h
    exact Subtype.ext (congrArg (fun p : Σ y : Y, C y => p.2.val) h)
  let N := {m : Op (G⊕B) // Assoc m ∧ Nil m}
  letI : Finite N := by dsimp [N,Op]; infer_instance
  letI : Finite (NilClasses (G⊕B)) := Finite.of_surjective (fun m : N => Quotient.mk _ m) (by
    intro y; refine Quotient.inductionOn y (fun m => ⟨m,rfl⟩))
  letI : Fintype Y := Fintype.ofFinite _
  letI (y : Y) : Finite (C y) := by dsimp [C]; infer_instance
  have hs := Nat.card_le_card_of_injective F hF
  rw [@Nat.card_sigma Y C _ (fun u => inferInstanceAs (Finite (C u)))] at hs
  refine hs.trans ?_
  have hf (y : Y) : Nat.card (C y) ≤ Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B) :=
    nil_class_fibre_bound e y.val
  calc
    _ ≤ ∑ _ : Y, Fintype.card (Equiv.Perm G)*Fintype.card (Equiv.Perm B) :=
      Finset.sum_le_sum (fun y _ => hf y)
    _ = _ := by
      change _ = Nat.card Y * _ * _
      rw [Nat.card_eq_fintype_card]
      simp [mul_assoc]
end MO357489.IsomorphismCount

namespace MO357489.PermCard
theorem perm_card_factorial {A : Type*} [Fintype A] [f : Fintype (Equiv.Perm A)] :
    Fintype.card (Equiv.Perm A) = (Fintype.card A).factorial := by
  classical
  let g : Fintype (Equiv.Perm A) := Equiv.instFintype
  have h : (@Fintype.card (Equiv.Perm A) g) = (Fintype.card A).factorial := Fintype.card_perm
  rw [Subsingleton.elim f g]
  exact h
end MO357489.PermCard

namespace MO357489.IsomorphismCount
theorem rank_nil_denominator {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]
    [Fintype (Equiv.Perm G)] [Fintype (Equiv.Perm B)]
    (ht : 4 ≤ Fintype.card B) (hat : Fintype.card B ≤ Fintype.card G) :
    ((Fintype.card B:ℝ)^(Fintype.card G*Fintype.card G))/2 ≤
      (Nat.card {c : NilClasses (G⊕B) // squareSize c = Fintype.card B}:ℝ) *
        (Fintype.card G).factorial * (Fintype.card B).factorial := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let A := {f : G×G → B // Function.Surjective f}
  letI : Fintype A := Fintype.ofFinite _
  have ht4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ)<t := by linarith
  have hta : (t:ℝ) ≤ a := by exact_mod_cast hat
  have ht1 : (1:ℝ) ≤ t := by linarith
  have hp : (((t:ℝ)-1)^(a*a))/(t:ℝ)^(a*a) ≤ Real.exp (-(t:ℝ)) := by
    rw [← div_pow]
    have h := Real.one_sub_le_exp_neg (1/(t:ℝ))
    have hh : ((t:ℝ)-1)/t ≤ Real.exp (-(1/(t:ℝ))) := by
      convert h using 1
      field_simp
    refine (pow_le_pow_left₀ (by positivity) hh (a*a)).trans ?_
    rw [← Real.exp_nat_mul]
    push_cast
    apply Real.exp_le_exp.mpr
    have hprod := mul_le_mul hta hta ht0.le (show 0 ≤ (a:ℝ) by positivity)
    have hA : (t:ℝ) ≤ (a:ℝ)*(a:ℝ)/(t:ℝ) := (le_div_iff₀ ht0).mpr hprod
    calc
      _ = -((a:ℝ)*(a:ℝ)/(t:ℝ)) := by ring
      _ ≤ _ := neg_le_neg hA
  have hE : (t:ℝ)*Real.exp (-(t:ℝ)) ≤ 1/2 := by
    rw [Real.exp_neg]
    have h := Real.quadratic_le_exp_of_nonneg ht0.le
    have hh := mul_nonneg ht0.le (show 0 ≤ (t:ℝ)-4 by linarith)
    have hh' : 2*(t:ℝ) ≤ Real.exp t := by nlinarith only [h,hh,ht0.le]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hh']
  have hn : (t:ℝ)*((t:ℝ)-1)^(a*a) ≤ (t:ℝ)^(a*a)/2 := by
    have hm := (mul_le_mul_of_nonneg_left hp ht0.le).trans hE
    rw [← mul_div_assoc] at hm
    have hh := (div_le_iff₀ (pow_pos ht0 _)).mp hm
    linarith only [hh]
  have hnn : t*(t-1)^(a*a) ≤ t^(a*a) := by
    have hCast : ((t*(t-1)^(a*a):ℕ):ℝ) ≤ ((t^(a*a):ℕ):ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ t by omega)]
      exact hn.trans (by linarith [show 0 ≤ (t:ℝ)^(a*a) by positivity])
    exact_mod_cast hCast
  have hs := @card_surjections_lower (G×G) B _ _ _ (inferInstanceAs (Fintype A))
  rw [Fintype.card_prod] at hs
  have hS : (t:ℝ)^(a*a) - (t:ℝ)*((t:ℝ)-1)^(a*a) ≤ (Nat.card A:ℝ) := by
    rw [Nat.card_eq_fintype_card]
    have hCast : ((t^(a*a)-t*(t-1)^(a*a):ℕ):ℝ) ≤ (Fintype.card A:ℝ) := by
      exact_mod_cast hs
    push_cast [Nat.cast_sub hnn,Nat.cast_sub (show 1 ≤ t by omega)] at hCast
    exact hCast
  have hB : (t:ℝ)^(a*a)/2 ≤ (Nat.card A:ℝ) := by linarith only [hn,hS]
  let e : B := (Fintype.equivFin B).symm ⟨0,by omega⟩
  have hc := nil_rank_class_count_from_surjections (G := G) e
  rw [PermCard.perm_card_factorial,PermCard.perm_card_factorial] at hc
  exact hB.trans (by exact_mod_cast hc)
end MO357489.IsomorphismCount

namespace MO357489.IsomorphismCount
open PermutationOrbits

abbrev RankNil {n : ℕ} (t : Fin (n+1)) :=
  {c : NilClasses (Fin n) // squareSize c = t.val}

theorem rankNil_denominator_on_fin {n : ℕ} (t : Fin (n+1)) (ht : 4 ≤ t.val) (ha : t.val ≤ n-t.val) :
    (t.val:ℝ)^((n-t.val)*(n-t.val))/2 ≤
      (Nat.card (RankNil t):ℝ)*(n-t.val).factorial*t.val.factorial := by
  classical
  let G := Fin (n-t.val)
  let B := Fin t.val
  letI : Fintype (Equiv.Perm G) := Fintype.ofFinite _
  letI : Fintype (Equiv.Perm B) := Fintype.ofFinite _
  have h := rank_nil_denominator (G := G) (B := B)
    (by simpa [B] using ht) (by simpa [G,B] using ha)
  let e : NilClasses (Fin n) ≃ NilClasses (G⊕B) := pullNilClass (rankCarrierEquiv t)
  have he : RankNil t ≃ {c : NilClasses (G⊕B) // squareSize c = Fintype.card B} := by
    have hE (c : NilClasses (Fin n)) : squareSize (e c) = squareSize c := by
      exact pullNilClass_squareSize (rankCarrierEquiv t) c
    refine ⟨fun c => ⟨e c.val,by rw [hE,c.property]; simp [B]⟩,
      fun c => ⟨e.symm c.val,by
        have hh := hE (e.symm c.val)
        rw [Equiv.apply_symm_apply,c.property] at hh
        simpa [B] using hh.symm⟩,
      fun c => Subtype.ext (e.symm_apply_apply c.val),
      fun c => Subtype.ext (e.apply_symm_apply c.val)⟩
  rw [← Nat.card_congr he] at h
  simpa [G,B] using h

theorem central_rank_image_relative {n : ℕ} (t : Fin (n+1)) (ht : 400 ≤ t.val)
    (hlog : 1000 ≤ Real.log (t.val:ℝ))
    (hlo : (9/5)*(t.val:ℝ)*Real.log (t.val:ℝ) ≤ (n-t.val:ℕ))
    (hhi : ((n-t.val:ℕ):ℝ) ≤ (11/5)*(t.val:ℝ)*Real.log (t.val:ℝ)) :
    (Nat.card (RankImage t):ℝ) ≤
      16*Real.exp (-(1/100)*((n-t.val:ℕ):ℝ)*Real.log (t.val:ℝ))*(Nat.card (RankNil t):ℝ) := by
  classical
  let a := n-t.val
  let v := t.val
  let G := Fin a
  let B := Fin v
  have vpos : (0:ℝ)<v := by exact_mod_cast (show 0 < v by omega)
  have hav : v ≤ a := by
    have hh := mul_le_mul_of_nonneg_left hlog vpos.le
    exact_mod_cast (show (v:ℝ) ≤ a by linarith only [hh,hlo,vpos])
  have ha : 3 ≤ a := by omega
  letI : Nonempty G := ⟨⟨0,by omega⟩⟩
  letI : Fintype (Equiv.Perm G) := Fintype.ofFinite _
  letI : Fintype (Equiv.Perm B) := Fintype.ofFinite _
  let P := Remainder (G := G) (B := B)
  letI := restrictedAction P (remainder_invariant (G := G) (B := B))
  obtain ⟨L,k,hL,hLL,he,hk,hlarge⟩ := Compressible.section4_integer_thresholds a ha
  let A := {m : Transport.Op G B // Transport.Section3Exceptional m}
  let A' := {m : Transport.Op G B // Transport.EventOps (Compressible.Section4Event L k) m}
  let C := MulAction.orbitRel.Quotient (Relabels G B) {m : Transport.Op G B // P m}
  have hC : Nat.card (RankImage t) ≤ Nat.card A+Nat.card A'+Nat.card C :=
    rank_image_central_cover t L k (by omega) he.le
  have h3 := Transport.section3_labelled_total (G := G) (B := B)
    (by simpa [B] using ht) (by simpa [B,v] using (show (500:ℝ) ≤ Real.log (t.val:ℝ) by linarith only [hlog]))
    (by simpa [G,B] using hlo) (by simpa [G,B] using hhi)
  have h4 := Transport.section4_labelled_total (G := G) (B := B) L k
    (by simpa [B] using ht) (by simpa [B] using hlog)
    (by simpa [G,B] using hlo) (by simpa [G,B] using hhi) (by simpa [G] using hL)
    (by simpa [G] using hLL) (by simpa [G] using hk) (by simpa [G] using hlarge)
  have h5 := small_remainder_orbits (G := G) (B := B)
    (by simpa [B] using ht) (by simpa [B] using hlog)
    (by simpa [G,B] using hlo) (by simpa [G,B] using hhi)
  rw [PermCard.perm_card_factorial,PermCard.perm_card_factorial] at h5
  have hD := rankNil_denominator_on_fin t (by omega) hav
  let Q := (v:ℝ)^(a*a)
  let D := (a.factorial:ℝ)*(v.factorial:ℝ)
  let E := Real.exp (-(1/100)*(a:ℝ)*Real.log (v:ℝ))
  have hQ : (0:ℝ) < Q := pow_pos vpos _
  have hD' : (0:ℝ) < D := by
    dsimp [D]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos a) (by exact_mod_cast Nat.factorial_pos v)
  have hE : (0:ℝ) ≤ E := Real.exp_nonneg _
  have hcomp (c : ℝ) (hc : (1/100:ℝ) ≤ c) :
    Real.exp (-c*(a:ℝ)*Real.log (v:ℝ)) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc)
      (by positivity)) (by linarith)
  have h3b : (Nat.card A:ℝ)*D/Q ≤ E+E := by
    refine (show (Nat.card A:ℝ)*D/Q ≤ Real.exp (-2*(a:ℝ)*Real.log (v:ℝ)) +
      Real.exp (-(1/2)*(a:ℝ)*Real.log (v:ℝ)) from by
        simpa [A,G,B,D,Q,mul_assoc] using h3).trans ?_
    exact add_le_add (hcomp 2 (by norm_num)) (hcomp (1/2) (by norm_num))
  have h4b : (Nat.card A':ℝ)*D/Q ≤ E := by
    refine (show (Nat.card A':ℝ)*D/Q ≤ Real.exp (-(1/2)*(a:ℝ)*Real.log (v:ℝ)) from by
        simpa [A',G,B,D,Q,mul_assoc] using h4).trans (hcomp (1/2) (by norm_num))
  have h5b : (Nat.card C:ℝ)*D/Q ≤ 5*E := by
    simpa [C,P,G,B,D,Q,E,mul_assoc] using h5
  have hu : (Nat.card (RankImage t):ℝ)*D/Q ≤ 8*E := by
    have hn : (Nat.card (RankImage t):ℝ) ≤ (Nat.card A:ℝ)+Nat.card A'+Nat.card C := by
      exact_mod_cast hC
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn hD'.le) hQ.le
    simp only [add_mul,add_div] at h
    linarith only [h,h3b,h4b,h5b]
  have hden : Q ≤ 2*(Nat.card (RankNil t):ℝ)*D := by
    have hh : Q/2 ≤ (Nat.card (RankNil t):ℝ)*D := by simpa [Q,D,mul_assoc] using hD
    linarith only [hh]
  apply (le_of_mul_le_mul_right _ hD')
  have h := (div_le_iff₀ hQ).mp hu
  have hh := mul_le_mul_of_nonneg_left hden (show 0 ≤ 8*E by positivity)
  change (Nat.card (RankImage t):ℝ)*D ≤ (16*E*(Nat.card (RankNil t):ℝ))*D
  nlinarith only [h,hh]
end MO357489.IsomorphismCount

namespace MO357489.OuterRank
open Real

noncomputable def coreLog (n t : ℝ) : ℝ :=
  (1-t/n)^2*Real.log (t+2) + (t/n)*min (t/n) (1-t/n)*Real.log n

noncomputable def optimum (n : ℝ) : ℝ := Real.log n - Real.log (Real.log n) - Real.log 2 - 1

theorem outer_large_fraction {n t : ℝ} (hn : 0 < n) (ht : t ≤ n)
    (hL : 1000 ≤ Real.log n) (hfrac : n/4 ≤ t) :
    coreLog n t ≤ optimum n - 1 := by
  let L := Real.log n
  let x := t/n
  have hL' : 1000 ≤ L := hL
  have hL0 : 0 ≤ L := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hn.le
  have hx1 : x ≤ 1 := (div_le_one hn).mpr ht
  have hxq : 1/4 ≤ x := (le_div_iff₀ hn).mpr (by linarith)
  have hnp : 1 ≤ n := by
    have h := Real.log_le_sub_one_of_pos hn
    linarith
  have hlog : Real.log (t+2) ≤ L+2 := by
    have hpos : 0 < t+2 := by linarith
    have h := Real.log_le_log hpos (by linarith : t+2 ≤ n*3)
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
    rw [Real.log_mul hn.ne' (by norm_num)] at h
    linarith
  have hlin : (1-x)^2+x*min x (1-x) ≤ 3/4 := by
    rw [show (1-x)^2+x*min x (1-x) ≤ 3/4 ↔
        (1-x)^2+x*min x (1-x) ≤ 3/4 by rfl]
    calc
      _ ≤ (1-x)^2+x*(1-x) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hx0) _
      _ = 1-x := by ring
      _ ≤ _ := by linarith
  have hsq : (1-x)^2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx1 hx0
    nlinarith only [h,hx0]
  have hbound : coreLog n t ≤ (3/4)*L+2 := by
    have h₁ := mul_le_mul_of_nonneg_left hlog (sq_nonneg (1-x))
    have h₂ := mul_le_mul_of_nonneg_right hlin hL0
    unfold coreLog
    change (1-x)^2*Real.log (t+2)+x*min x (1-x)*L ≤ _
    nlinarith only [h₁,h₂,hsq]
  have hLn : Real.log L ≤ L/10 := by
    rw [← Real.log_exp (L/10)]
    apply Real.log_le_log (by linarith)
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L/10 by linarith)
    have hfac := mul_nonneg hL0 (show 0 ≤ L-200 by linarith)
    nlinarith only [h,hfac,hL0]
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  unfold optimum
  change coreLog n t ≤ L - Real.log L - Real.log 2 - 1 - 1
  linarith only [hbound,hLn,h2,hL']
end MO357489.OuterRank

namespace MO357489.OuterRank
theorem outer_tiny_fraction {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hL : 1000 ≤ Real.log n) (hfrac : t ≤ n/(100*Real.log n)) :
    coreLog n t ≤ optimum n - 1/2 := by
  let L := Real.log n
  let x := t/n
  have hL' : 1000 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hE := Real.quadratic_le_exp_of_nonneg hL0.le
  rw [show Real.exp L = n from Real.exp_log hn] at hE
  have hnL : 200*L ≤ n := by
    have hfac := mul_nonneg hL0.le (show 0 ≤ L-400 by linarith)
    nlinarith only [hE,hfac,hL0]
  have hden : 0 < 100*L := by positivity
  have hfrac' : t ≤ n/(100*L) := hfrac
  have hLn : 2 ≤ n/(100*L) := by
    apply (le_div_iff₀ hden).mpr
    linarith only [hnL]
  have htop : t+2 ≤ n/(50*L) := by
    calc
      _ ≤ n/(100*L) + n/(100*L) := add_le_add hfrac' hLn
      _ = _ := by ring
  have ht0 : 0 < t+2 := by linarith
  have hlog := Real.log_le_log ht0 htop
  rw [Real.log_div hn.ne' (by positivity), Real.log_mul (by norm_num : (50:ℝ) ≠ 0) hL0.ne'] at hlog
  have hx0 : 0 ≤ x := div_nonneg ht hn.le
  have hxsmall : x ≤ 1/(100*L) := by
    apply (div_le_iff₀ hn).mpr
    calc
      t ≤ n/(100*L) := hfrac
      _ = (1/(100*L))*n := by ring
  have hx1 : x ≤ 1 := hxsmall.trans ((div_le_one hden).mpr (by linarith))
  have hsq : (1-x)^2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx1 hx0
    nlinarith only [h,hx0]
  have h1 : (1-x)^2*Real.log (t+2) ≤ Real.log (t+2) := by
    have h := mul_le_mul_of_nonneg_right hsq (Real.log_nonneg (show (1:ℝ) ≤ t+2 by linarith))
    simpa using h
  have h2 : x*min x (1-x)*L ≤ 1/4 := by
    have hxL : x*L ≤ 1/100 := by
      have h := mul_le_mul_of_nonneg_right hxsmall hL0.le
      calc
        _ ≤ 1/(100*L)*L := h
        _ = _ := by field_simp
    have hxM : x*min x (1-x) ≤ x := by
      have hm := (min_le_left x (1-x)).trans hx1
      simpa using mul_le_mul_of_nonneg_left hm hx0
    exact (mul_le_mul_of_nonneg_right hxM hL0.le).trans (hxL.trans (by norm_num))
  have hhalf : (1/2:ℝ) ≤ Real.log 2 := by
    have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at he
    norm_num at he
    linarith
  have h50 : 5*Real.log 2 ≤ Real.log 50 := by
    have h := Real.log_le_log (show (0:ℝ)<(2:ℝ)^5 by norm_num)
      (show (2:ℝ)^5 ≤ 50 by norm_num)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  unfold coreLog optimum
  change (1-x)^2*Real.log (t+2)+x*min x (1-x)*L ≤ L-Real.log L-Real.log 2-1-1/2
  change Real.log (t+2) ≤ L-(Real.log 50+Real.log L) at hlog
  linarith only [h1,h2,hlog,h50,hhalf]
end MO357489.OuterRank

namespace MO357489.OuterRank
theorem outer_large_scaled {n t : ℝ} (hn : 0 < n)
    (hL : 1000 ≤ Real.log n) (hfrac : t ≤ n/4)
    (hscaled : 100 ≤ (t/n)*Real.log n) :
    coreLog n t ≤ optimum n - 1 := by
  let L := Real.log n
  let x := t/n
  let c := x*L
  have hL' : 1000 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hc : (100:ℝ) ≤ c := hscaled
  have hx : x ≤ 1/4 := (div_le_iff₀ hn).mpr (by linarith)
  have hx0 : 0 < x := (pos_of_mul_pos_left (by linarith : 0 < x*L) hL0.le)
  have ht0 : 0 < t := (div_pos_iff_of_pos_right hn).mp hx0
  have hrepr : t = (n/L)*c := by
    dsimp [c,x]
    field_simp
  have hE := Real.quadratic_le_exp_of_nonneg hL0.le
  rw [show Real.exp L = n from Real.exp_log hn] at hE
  have hNL : 1 ≤ n/L := by
    apply (le_div_iff₀ hL0).mpr
    nlinarith only [hE,sq_nonneg L]
  have ht2 : 2 ≤ t := by
    rw [hrepr]
    have h := mul_le_mul hNL hc (by norm_num : (0:ℝ)≤100) (by positivity : 0 ≤ n/L)
    linarith
  have hll : Real.log L ≤ L/10 := by
    rw [← Real.log_exp (L/10)]
    apply Real.log_le_log hL0
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L/10 by linarith)
    have hfac := mul_nonneg hL0.le (show 0 ≤ L-200 by linarith)
    nlinarith only [h,hfac,hL0]
  have hbase : Real.log t = L-Real.log L+Real.log c := by
    rw [hrepr,Real.log_mul (div_pos hn hL0).ne' (show c ≠ 0 by linarith),
      Real.log_div hn.ne' hL0.ne']
  have hlow : (9/10:ℝ)*L ≤ Real.log (t+2) := by
    have h := Real.log_le_log ht0 (show t ≤ t+2 by linarith)
    have hcn := Real.log_nonneg (show (1:ℝ) ≤ c by linarith)
    linarith only [h,hcn,hbase,hll]
  have hhigh : Real.log (t+2) ≤ L-Real.log L+Real.log (2*c) := by
    have h := Real.log_le_log (show 0 < t+2 by linarith) (show t+2 ≤ t*2 by linarith)
    rw [Real.log_mul ht0.ne' (by norm_num : (2:ℝ)≠0),hbase,
      add_assoc, ← Real.log_mul (show c ≠ 0 by linarith) (by norm_num : (2:ℝ) ≠ 0),
      mul_comm c] at h
    exact h
  have hx2 : x^2 ≤ (1/4)*x := by
    have h := mul_le_mul_of_nonneg_left hx hx0.le
    nlinarith only [h]
  have hf : (1:ℝ)*x*L + x^2*L ≤ (2*x-x^2)*Real.log (t+2) := by
    have hpos : 0 ≤ 2*x-x^2 := by linarith only [hx0.le,hx2]
    have hh := mul_le_mul_of_nonneg_left hlow hpos
    have hp := mul_le_mul_of_nonneg_right hx2 hL0.le
    have hp0 := mul_nonneg hx0.le hL0.le
    linarith only [hh,hp,hp0]
  have hcore : coreLog n t ≤ Real.log (t+2)-c := by
    have hm : x*min x (1-x) ≤ x^2 := by
      have h := mul_le_mul_of_nonneg_left (min_le_left x (1-x)) hx0.le
      nlinarith only [h]
    have hh := mul_le_mul_of_nonneg_right hm hL0.le
    unfold coreLog
    change (1-x)^2*Real.log (t+2)+x*min x (1-x)*L ≤ Real.log (t+2)-x*L
    linarith only [hf,hh]
  have hcLog : Real.log (2*c) ≤ c/2 := by
    rw [← Real.log_exp (c/2)]
    apply Real.log_le_log (by positivity)
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c/2 by linarith)
    have hfac := mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ c-16 by linarith)
    nlinarith only [h,hfac,hc]
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  unfold optimum
  change coreLog n t ≤ L-Real.log L-Real.log 2-1-1
  linarith only [hcore,hhigh,hcLog,hc,h2]
end MO357489.OuterRank

namespace MO357489.OuterRank
theorem outer_middle_fraction {n t : ℝ} (hn : 0 < n) (ht : t ≤ n)
    (hL : 10^20 ≤ Real.log n)
    (hsmall : (1/100:ℝ) ≤ (t/n)*Real.log n)
    (hbig : (t/n)*Real.log n ≤ 100)
    (hnot : ¬ ((9/5)*(t:ℝ)*Real.log t ≤ n-t ∧ n-t ≤ (11/5)*(t:ℝ)*Real.log t)) :
    coreLog n t ≤ optimum n - 1/10000 := by
  let L := Real.log n
  let x := t/n
  let c := x*L
  have hL' : (10:ℝ)^20 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hcLo : (1/100:ℝ) ≤ c := hsmall
  have hcHi : c ≤ 100 := hbig
  have hx0 : 0 < x := pos_of_mul_pos_left hc0 hL0.le
  have hx1 : x ≤ 1 := (div_le_one hn).mpr ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right hn).mp hx0
  have hrepr : t = (n/L)*c := by dsimp [c,x]; field_simp
  have hE := Real.quadratic_le_exp_of_nonneg hL0.le
  rw [show Real.exp L = n from Real.exp_log hn] at hE
  have htL : L/200 ≤ t := by
    have h : L/2 ≤ n/L := by
      apply (le_div_iff₀ hL0).mpr
      nlinarith only [hE,hL0]
    rw [hrepr]
    have h' := mul_le_mul h hcLo (by norm_num : (0:ℝ)≤1/100) (by positivity : 0≤n/L)
    linarith only [h']
  have hLt : Real.log L ≤ L/10^8 := by
    rw [← Real.log_exp (L/10^8)]
    apply Real.log_le_log hL0
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L/10^8 by linarith)
    have hf := mul_nonneg hL0.le (show 0 ≤ L-2*10^16 by linarith)
    nlinarith only [h,hf,hL0]
  have hlogc : -100 ≤ Real.log c := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hc0)
    rw [Real.log_inv] at h
    have hh : c⁻¹ ≤ 100 := (inv_le_iff_one_le_mul₀ hc0).mpr (by linarith)
    linarith only [h,hh]
  have hlogt : Real.log t = L-Real.log L+Real.log c := by
    rw [hrepr,Real.log_mul (div_pos hn hL0).ne' hc0.ne', Real.log_div hn.ne' hL0.ne']
  have hlogtU : Real.log t ≤ L := Real.log_le_log ht0 ht
  have hlogtL : (999/1000:ℝ)*L ≤ Real.log t := by
    linarith only [hlogt,hLt,hlogc,hL']
  have hxsmall : x ≤ 1/1000 := by
    have h := mul_le_mul_of_nonneg_left hL' hx0.le
    have hh : x*L ≤ 100 := hcHi
    linarith only [h,hh]
  have hxN : x*n = t := div_mul_cancel₀ t hn.ne'
  have hsep : c < 48/100 ∨ 53/100 < c := by
    by_contra! h
    apply hnot
    have hu := mul_le_mul_of_nonneg_left hlogtU hx0.le
    have hl := mul_le_mul_of_nonneg_left hlogtL hx0.le
    have hc1 : (48/100:ℝ) ≤ x*L := h.1
    have hc2 : x*L ≤ (53/100:ℝ) := h.2
    have h1 : (9/5)*(x*Real.log t) ≤ 1-x := by linarith only [hu,hxsmall,hc2]
    have h2 : 1-x ≤ (11/5)*(x*Real.log t) := by nlinarith only [hl,hx0.le,hc1]
    have g₁ := mul_le_mul_of_nonneg_right h1 hn.le
    have g₂ := mul_le_mul_of_nonneg_right h2 hn.le
    constructor
    · calc
        _ = ((9/5)*(x*Real.log t))*n := by rw [← hxN]; ring
        _ ≤ (1-x)*n := g₁
        _ = _ := by rw [← hxN]; ring
    · calc
        _ = (1-x)*n := by rw [← hxN]; ring
        _ ≤ ((11/5)*(x*Real.log t))*n := g₂
        _ = _ := by rw [← hxN]; ring
  have hgap : Real.log (2*c)-2*c+1 ≤ -(1/2500:ℝ) := by
    let y := Real.sqrt (2*c)
    have hy : 0 < y := Real.sqrt_pos.2 (by positivity)
    have hy2 : y^2 = 2*c := Real.sq_sqrt (by positivity)
    have he := Real.log_le_sub_one_of_pos hy
    have hel : Real.log (2*c) = 2*Real.log y := by rw [← hy2,Real.log_pow]; norm_num
    have hs : (1/2500:ℝ) ≤ (y-1)^2 := by
      rcases hsep with h|h
      · have hh : y ≤ 98/100 := by
          by_contra! hn'
          have hpp := mul_nonneg (show 0 ≤ y-98/100 by linarith) (show 0 ≤ y+98/100 by linarith)
          nlinarith only [hy2,h,hpp]
        have hpp := mul_nonneg (show 0 ≤ (98/100:ℝ)-y by linarith) (show 0 ≤ (102/100:ℝ)-y by linarith)
        nlinarith only [hpp]
      · have hh : 102/100 ≤ y := by
          by_contra! hn'
          have hpp := mul_nonneg (show 0 ≤ 102/100-y by linarith) (show 0 ≤ y+102/100 by linarith)
          nlinarith only [hy2,h,hpp]
        have hpp := mul_nonneg (show 0 ≤ y-(102/100:ℝ) by linarith) (show 0 ≤ y-98/100 by linarith)
        nlinarith only [hpp]
    nlinarith only [he,hel,hy2,hs]
  have hd : Real.log (t+2) ≤ Real.log t+2/t := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+2/t by positivity)
    have he : t+2=t*(1+2/t) := by field_simp
    rw [he, Real.log_mul ht0.ne' (show 1+2/t ≠ 0 by positivity)]
    linarith only [h]
  have hsq : (1-x)^2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx1 hx0.le
    nlinarith only [h,hx0.le]
  have hcore : coreLog n t ≤ Real.log t-2*c +2*x*(Real.log L+100)+2*x^2*L+2/t := by
    have h₁ := mul_le_mul_of_nonneg_left hd (sq_nonneg (1-x))
    have h₂ := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2/t by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hlogtU (sq_nonneg x)
    have h₄ := mul_le_mul_of_nonneg_left
      (show L-(Real.log L+100) ≤ Real.log t by linarith only [hlogt,hlogc]) hx0.le
    have hm := mul_le_mul_of_nonneg_left (min_le_left x (1-x)) hx0.le
    have h₅ := mul_le_mul_of_nonneg_right hm hL0.le
    unfold coreLog
    change (1-x)^2*Real.log (t+2)+x*min x (1-x)*L ≤
      Real.log t-2*(x*L)+2*x*(Real.log L+100)+2*x^2*L+2/t
    linarith only [h₁,h₂,h₃,h₄,h₅]
  have hxPrec : x ≤ 1/10^14 := by
    have h := mul_le_mul_of_nonneg_left hL' hx0.le
    have hh : x*L ≤ 100 := hcHi
    linarith only [h,hh]
  have hErr1 : 2*x*(Real.log L+100) ≤ 1/10^5 := by
    have h := mul_le_mul_of_nonneg_left hLt hx0.le
    have hh : x*L ≤ 100 := hcHi
    linarith only [h,hh,hxPrec]
  have hErr2 : 2*x^2*L ≤ 1/10^5 := by
    have hh : x*L ≤ 100 := hcHi
    have h := mul_le_mul_of_nonneg_left hh hx0.le
    linarith only [h,hxPrec]
  have hErr3 : 2/t ≤ 1/10^5 := by
    apply (div_le_iff₀ ht0).mpr
    linarith only [htL,hL']
  have hlog2c : Real.log (2*c) = Real.log 2+Real.log c :=
    Real.log_mul (by norm_num) hc0.ne'
  unfold optimum
  change coreLog n t ≤ L-Real.log L-Real.log 2-1-1/10000
  linarith only [hcore,hErr1,hErr2,hErr3,hgap,hlogt,hlog2c]
end MO357489.OuterRank

namespace MO357489.OuterRank
theorem outer_rank_uniform_gap {n t : ℝ} (hn : 0 < n) (ht0 : 0 ≤ t) (ht : t ≤ n)
    (hL : 10^20 ≤ Real.log n)
    (hnot : ¬ ((9/5)*t*Real.log t ≤ n-t ∧ n-t ≤ (11/5)*t*Real.log t)) :
    coreLog n t ≤ optimum n - 1/10000 := by
  have hsmall : 1000 ≤ Real.log n := by linarith
  by_cases h₁ : n/4 ≤ t
  · have h := outer_large_fraction hn ht hsmall h₁
    linarith only [h]
  by_cases h₂ : t ≤ n/(100*Real.log n)
  · have h := outer_tiny_fraction hn ht0 hsmall h₂
    linarith only [h]
  by_cases h₃ : 100 ≤ (t/n)*Real.log n
  · have h := outer_large_scaled hn hsmall (le_of_not_ge h₁) h₃
    linarith only [h]
  have hl : (1/100:ℝ) ≤ (t/n)*Real.log n := by
    have hpos : 0 < 100*Real.log n := by positivity
    have h := (div_le_iff₀ hpos).mp (le_of_not_ge h₂ : n/(100*Real.log n) ≤ t)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn).mpr
    linarith only [h]
  exact outer_middle_fraction hn ht hL hl (le_of_not_ge h₃) hnot
end MO357489.OuterRank

namespace MO357489.OuterRank
theorem anchor_raw_log_lower {n : ℝ} (hn : 0 < n) (hL : 10^20 ≤ Real.log n) :
    let t := (⌊n/(2*Real.log n)⌋₊ : ℝ)
    1 ≤ t ∧ t ≤ n ∧ optimum n - 1/100000 ≤ (1-t/n)^2*Real.log t := by
  let L := Real.log n
  let v := n/(2*L)
  let t := (⌊v⌋₊:ℝ)
  let x := t/n
  let c := x*L
  have hL' : (10:ℝ)^20 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hnL := Real.quadratic_le_exp_of_nonneg hL0.le
  rw [show Real.exp L = n from Real.exp_log hn] at hnL
  have hv : L/4 ≤ v := by
    apply (le_div_iff₀ (show 0 < 2*L by positivity)).mpr
    nlinarith only [hnL,hL0]
  have htv : t ≤ v := Nat.floor_le (by dsimp [v]; positivity)
  have hvt : v < t+1 := Nat.lt_floor_add_one _
  have ht : 1 ≤ t := by linarith only [hv,hvt,hL']
  have ht0 : 0 < t := by linarith
  have htn : t ≤ n := by
    refine htv.trans ?_
    apply (div_le_iff₀ (show 0 < 2*L by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*L by linarith) hn.le
    linarith only [h]
  have hx : 0 ≤ x := div_nonneg ht0.le hn.le
  have hxH : x*L ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 2*L by positivity)).mp htv
    have hh : x*n = t := div_mul_cancel₀ t hn.ne'
    apply (le_of_mul_le_mul_right _ hn)
    calc
      (x*L)*n = (t*(2*L))/2 := by rw [← hh]; ring
      _ ≤ (1/2:ℝ)*n := by linarith only [h]
  have hcprec : (1/2:ℝ) - 1/10^8 ≤ c := by
    have hh : x*n = t := div_mul_cancel₀ t hn.ne'
    have h := mul_lt_mul_of_pos_right hvt (show 0 < 2*L by positivity)
    have h₁ : v*(2*L) = n := by dsimp [v]; field_simp
    rw [h₁] at h
    have h₂ : (t+1)*(2*L) = 2*c*n+2*L := by dsimp [c]; rw [←hh]; ring
    rw [h₂] at h
    have h₃ : 2*L ≤ (2/10^8:ℝ)*n := by
      have hf := mul_nonneg hL0.le (show 0 ≤ L-2*10^8 by linarith)
      nlinarith only [hf,hnL,hL0]
    have h' : ((1/2:ℝ)-1/10^8)*n ≤ c*n := by linarith only [h,h₃]
    exact le_of_mul_le_mul_right h' hn
  have hc0 : 0 < c := by linarith only [hcprec]
  have hlogc : -(1/10^6:ℝ) ≤ Real.log (2*c) := by
    have hpos : (0:ℝ)<2*c := by positivity
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hi : (2*c)⁻¹ ≤ 1+1/10^6 := by
      apply (inv_le_iff_one_le_mul₀ hpos).mpr
      linarith only [hcprec]
    linarith only [h,hi]
  have hrepr : t = (n/L)*c := by dsimp [c,x]; field_simp
  have hlogt : Real.log t = L-Real.log L+Real.log c := by
    rw [hrepr,Real.log_mul (div_pos hn hL0).ne' hc0.ne', Real.log_div hn.ne' hL0.ne']
  have hlog2c : Real.log (2*c) = Real.log 2+Real.log c := Real.log_mul (by norm_num) hc0.ne'
  have hlogU : Real.log t ≤ L := Real.log_le_log ht0 htn
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hremain : Real.log t-1 ≤ (1-x)^2*Real.log t := by
    have hxL := mul_le_mul_of_nonneg_left hlogU hx
    have hsq := mul_nonneg (sq_nonneg x) hlog0
    linarith only [hxL,hsq,hxH]
  change 1 ≤ t ∧ t ≤ n ∧ _
  refine ⟨ht,htn,?_⟩
  unfold optimum
  change L-Real.log L-Real.log 2-1-1/100000 ≤ (1-x)^2*Real.log t
  linarith only [hremain,hlogt,hlog2c,hlogc]
end MO357489.OuterRank

namespace MO357489.OuterRank
noncomputable def anchor (n : ℕ) : ℕ := ⌊(n:ℝ)/(2*Real.log (n:ℝ))⌋₊

theorem outer_rank_raw_ratio {n t : ℕ} (hn : 0 < n) (ht : t ≤ n)
    (hL : 10^20 ≤ Real.log (n:ℝ))
    (hnot : ¬ ((9/5)*(t:ℝ)*Real.log (t:ℝ) ≤ (n:ℝ)-t ∧
      (n:ℝ)-t ≤ (11/5)*(t:ℝ)*Real.log (t:ℝ))) :
    ((t:ℝ)+2)^((n-t)*(n-t)) * (n:ℝ)^(min (n-t) t*t) ≤
      (anchor n:ℝ)^((n-anchor n)*(n-anchor n))*Real.exp (-(n:ℝ)^2/20000) := by
  let v := anchor n
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have htR : (t:ℝ) ≤ n := by exact_mod_cast ht
  obtain ⟨hv0,hvN,hvL⟩ := anchor_raw_log_lower hnR hL
  change (1:ℝ) ≤ v at hv0
  change (v:ℝ) ≤ n at hvN
  change optimum n - 1/100000 ≤ (1-(v:ℝ)/(n:ℝ))^2*Real.log v at hvL
  have hv' : v ≤ n := by exact_mod_cast hvN
  have hV : (0:ℝ)<v := by linarith
  have hU := outer_rank_uniform_gap hnR (show (0:ℝ) ≤ t by positivity) htR hL hnot
  have hs : coreLog n t ≤ (1-(v:ℝ)/(n:ℝ))^2*Real.log v-1/20000 := by
    linarith only [hU,hvL]
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))
  have hleft : 0 < ((t:ℝ)+2)^((n-t)*(n-t))*(n:ℝ)^(min (n-t) t*t) := by positivity
  have hright : 0 < (v:ℝ)^((n-v)*(n-v))*Real.exp (-(n:ℝ)^2/20000) := by positivity
  apply (Real.log_le_log_iff hleft hright).mp
  rw [Real.log_mul (pow_pos (by positivity : 0 < (t:ℝ)+2) _).ne' (pow_pos hnR _).ne',
    Real.log_mul (pow_pos hV _).ne' (Real.exp_ne_zero _),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast [Nat.cast_sub ht,Nat.cast_sub hv']
  have hA : (1-(t:ℝ)/(n:ℝ))*(n:ℝ) = (n:ℝ)-t := by field_simp
  have hB : ((t:ℝ)/(n:ℝ))*(n:ℝ) = t := div_mul_cancel₀ _ hnR.ne'
  have hC : (1-(v:ℝ)/(n:ℝ))*(n:ℝ) = (n:ℝ)-v := by field_simp
  have hM : (n:ℝ)*min ((t:ℝ)/(n:ℝ)) (1-(t:ℝ)/(n:ℝ)) = min ((n:ℝ)-t) (t:ℝ) := by
    rw [mul_min_of_nonneg _ _ hnR.le, mul_comm (n:ℝ) ((t:ℝ)/(n:ℝ)),
      mul_comm (n:ℝ) (1-(t:ℝ)/(n:ℝ)), hA,hB,min_comm]
  have ha : (n:ℝ)^2*coreLog n t =
      ((n:ℝ)-t)*((n:ℝ)-t)*Real.log ((t:ℝ)+2) +
      min ((n:ℝ)-t) (t:ℝ)*(t:ℝ)*Real.log n := by
    calc
      _ = ((1-(t:ℝ)/(n:ℝ))*(n:ℝ))*((1-(t:ℝ)/(n:ℝ))*(n:ℝ))*Real.log ((t:ℝ)+2) +
          ((n:ℝ)*min ((t:ℝ)/(n:ℝ)) (1-(t:ℝ)/(n:ℝ)))*(((t:ℝ)/(n:ℝ))*(n:ℝ))*Real.log n := by
            unfold coreLog; ring
      _ = _ := by rw [hA,hM,hB]
  have hb : (n:ℝ)^2*((1-(v:ℝ)/(n:ℝ))^2*Real.log v-1/20000) =
      ((n:ℝ)-v)*((n:ℝ)-v)*Real.log v-(n:ℝ)^2/20000 := by
    rw [← hC]
    ring
  rw [ha,hb] at hh
  simpa only [sub_eq_add_neg,neg_div] using hh
end MO357489.OuterRank

namespace MO357489.OuterRank
def Central (n t : ℕ) : Prop :=
  (9/5)*(t:ℝ)*Real.log (t:ℝ) ≤ (n:ℝ)-(t:ℝ) ∧
  (n:ℝ)-(t:ℝ) ≤ (11/5)*(t:ℝ)*Real.log (t:ℝ)

theorem central_threshold {n t : ℕ} (hn : 0 < n) (hL : 10^20 ≤ Real.log (n:ℝ))
    (h : Central n t) : 400 ≤ t ∧ 1000 ≤ Real.log (t:ℝ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro he
    subst t
    have hd := h.2
    norm_num at hd
    linarith
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  have hl : 1000 ≤ Real.log (t:ℝ) := by
    by_contra! htL
    have hmul := mul_le_mul_of_nonneg_left htL.le htR.le
    have hbound : (n:ℝ) ≤ (2201:ℝ)*(t:ℝ) := by linarith only [hmul,h.2]
    have hh := Real.log_le_log hnR hbound
    rw [Real.log_mul (by norm_num) htR.ne'] at hh
    have h2201 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2201 by norm_num)
    linarith only [hh,h2201,htL,hL]
  refine ⟨?_,hl⟩
  have hh := Real.log_le_sub_one_of_pos htR
  exact_mod_cast (show (400:ℝ) ≤ t by linarith only [hh,hl])

theorem anchor_size {n : ℕ} (hn : 0 < n) (hL : 10^20 ≤ Real.log (n:ℝ)) :
    4 ≤ anchor n ∧ anchor n ≤ n-anchor n ∧ anchor n ≤ n := by
  let L := Real.log (n:ℝ)
  let v := (n:ℝ)/(2*L)
  let t := anchor n
  have hL' : (10:ℝ)^20 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hnL := Real.quadratic_le_exp_of_nonneg hL0.le
  rw [show Real.exp L = n from Real.exp_log hnR] at hnL
  have hv : L/4 ≤ v := by
    apply (le_div_iff₀ (show 0 < 2*L by positivity)).mpr
    nlinarith only [hnL,hL0]
  have htv : (t:ℝ) ≤ v := Nat.floor_le (by positivity)
  have hvt : v < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have ht : 4 ≤ t := by exact_mod_cast (show (4:ℝ) ≤ t by linarith only [hv,hvt,hL'])
  have htn : (t:ℝ) ≤ (n:ℝ)/2 := htv.trans (by
    dsimp [v]
    apply div_le_div_of_nonneg_left hnR.le (by norm_num)
    linarith only [hL'])
  have hh : 2*t ≤ n := by exact_mod_cast (show (2:ℝ)*(t:ℝ) ≤ n by linarith only [htn])
  exact ⟨ht,by omega,by omega⟩

theorem outer_poly_overhead {n : ℕ} (hn : 0 < n) (hL : 10^20 ≤ Real.log (n:ℝ)) :
    2*((n:ℝ)+1)*(n:ℝ)^n*Real.exp (-(n:ℝ)^2/20000) ≤
      Real.exp (-(n:ℝ)^2/40000) := by
  let L := Real.log (n:ℝ)
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hL' : (10:ℝ)^20 ≤ L := hL
  have hL0 : 0 ≤ L := by linarith
  have hnL := Real.quadratic_le_exp_of_nonneg hL0
  rw [show Real.exp L = n from Real.exp_log hn0] at hnL
  have hn4 : 100000*(L:ℝ) ≤ n := by
    have h := mul_nonneg hL0 (show 0 ≤ L-200000 by linarith)
    nlinarith only [h,hnL,hL0]
  have hn1 : (1:ℝ) ≤ n := by linarith only [hn4,hL']
  have hlogP : Real.log ((n:ℝ)+1) ≤ L+1 := by
    have h := Real.log_le_log (show 0 < (n:ℝ)+1 by positivity)
      (show (n:ℝ)+1 ≤ (n:ℝ)*2 by linarith only [hn1])
    rw [Real.log_mul hn0.ne' (by norm_num)] at h
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [h,h2]
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hN2 : (n:ℝ)*L ≤ (n:ℝ)^2/100000 := by
    have h := mul_le_mul_of_nonneg_left hn4 hn0.le
    linarith only [h]
  have hsmall : L+2 ≤ (n:ℝ)*L := by
    have h := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n by linarith only [hn4,hL']) hL0
    linarith only [h,hL']
  have hp₁ : 0 < 2*((n:ℝ)+1) := by positivity
  have hp₂ : 0 < (n:ℝ)^n := by positivity
  apply (Real.log_le_log_iff (mul_pos (mul_pos hp₁ hp₂) (Real.exp_pos _)) (Real.exp_pos _)).mp
  rw [Real.log_mul (mul_pos hp₁ hp₂).ne' (Real.exp_ne_zero _),
    Real.log_mul hp₁.ne' hp₂.ne',Real.log_mul (by norm_num : (2:ℝ)≠0)
      (by positivity : (n:ℝ)+1 ≠ 0),Real.log_pow,Real.log_exp,Real.log_exp]
  change Real.log 2 + Real.log ((n:ℝ)+1) + (n:ℝ)*L + (-(n:ℝ)^2/20000) ≤ -(n:ℝ)^2/40000
  linarith only [h2,hlogP,hsmall,hN2,sq_nonneg (n:ℝ)]
end MO357489.OuterRank

namespace MO357489.PermutationOrbits
theorem completion_with_row_cover {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (r : ℕ) (f : G×G → G⊕B)
    (hf : ∃ R : Finset G, R.card ≤ r ∧
      ∀ x y b, f (x,y) = Sum.inr b → ∃ u ∈ R, ∃ z, f (u,z) = Sum.inr b) :
    Nat.card {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = f} ≤
      (Fintype.card G+Fintype.card B)^(r*Fintype.card B) := by
  classical
  obtain ⟨R,hR,hcov⟩ := hf
  let S := {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = f}
  let U := ↥R × B → G⊕B
  let F (m : S) (i : ↥R×B) := m.val (.inl i.1.val) (.inr i.2)
  let Rowan : G⊕B → Prop := fun x => ∃ r ∈ R, x = Sum.inl r
  have hSub : ∀ x, Rowan x → Transport.Gen x := by rintro _ ⟨r,_,rfl⟩; exact ⟨r,rfl⟩
  have hFi : Function.Injective F := by
    intro m n hh
    have he (m : S) (x y : G) : m.val (.inl x) (.inl y) = f (x,y) := congrFun m.property.2 (x,y)
    have hCore : ∀ x y, Transport.Gen x → Transport.Gen y → m.val x y = n.val x y := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact (he m x y).trans (he n x y).symm
    have hSide : ∀ x y, Rowan x → ¬ Transport.Gen y → m.val x y = n.val x y := by
      rintro x y ⟨r,hr,rfl⟩ hy
      cases y with
      | inl g => exact False.elim (hy ⟨g,rfl⟩)
      | inr b => exact congrFun hh (⟨r,hr⟩,b)
    have hc : ∀ x y, Transport.Gen x → Transport.Gen y → ¬ Transport.Gen (m.val x y) →
        ∃ u v, Rowan u ∧ Transport.Gen v ∧ m.val u v = m.val x y := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hn
      cases hb : m.val (.inl x) (.inl y) with
      | inl g => exact False.elim (hn ⟨g,hb⟩)
      | inr b =>
        obtain ⟨u,hu,v,hv⟩ := hcov x y b ((he m x y).symm.trans hb)
        exact ⟨.inl u,.inl v,⟨u,hu,rfl⟩,⟨v,rfl⟩,(he m u v).trans hv⟩
    apply Subtype.ext
    funext x y
    exact operations_eq_of_cover m.val n.val m.property.1.1 n.property.1.1 Transport.Gen Rowan
      hSub hCore hSide hc m.property.1.2.1 x y
  have hi := Nat.card_le_card_of_injective F hFi
  have hU : Nat.card U = (Fintype.card G+Fintype.card B)^(R.card*Fintype.card B) := by
    rw [Nat.card_eq_fintype_card]
    dsimp [U]
    rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
  change Nat.card S ≤ Nat.card U at hi
  rw [hU] at hi
  by_cases hpos : 0 < Fintype.card G+Fintype.card B
  · exact hi.trans (Nat.pow_le_pow_right hpos (Nat.mul_le_mul_right _ hR))
  · have h0 : Fintype.card B = 0 := by omega
    simp only [h0,Nat.mul_zero,pow_zero] at hi ⊢
    exact hi

end MO357489.PermutationOrbits

namespace MO357489.PermutationOrbits
open scoped BigOperators
theorem cover_all_ranks {G B : Type} [Fintype G] [Fintype B] [DecidableEq G]
    (f : G×G → G⊕B) :
    ∃ R : Finset G, R.card ≤ min (Fintype.card G) (Fintype.card B) ∧
      ∀ x y b, f (x,y) = Sum.inr b → ∃ r ∈ R, ∃ z, f (r,z) = Sum.inr b := by
  classical
  let D := (Finset.univ : Finset B).filter (fun b => ∃ x y, f (x,y) = Sum.inr b)
  have hb (b : ↥D) : ∃ x y, f (x,y) = Sum.inr b.val := (Finset.mem_filter.mp b.property).2
  let pick (b : ↥D) := Classical.choose (hb b)
  let R := (Finset.univ : Finset (↥D)).image pick
  have hr : R.card ≤ D.card := by
    simpa [R] using (Finset.card_image_le (s := (Finset.univ : Finset (↥D))) (f := pick))
  refine ⟨R,le_min (Finset.card_le_univ _) (hr.trans (Finset.card_le_univ _)),?_⟩
  intro x y b hb'
  let v : ↥D := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,hb'⟩⟩
  exact ⟨pick v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,Classical.choose_spec (hb v)⟩

theorem valid_rank_encoding_bound {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B] :
    Nat.card {m : Transport.Op G B // Transport.Valid m} ≤
      (Fintype.card B+2)^(Fintype.card G*Fintype.card G) *
      (Fintype.card G+Fintype.card B)^(min (Fintype.card G) (Fintype.card B)*Fintype.card B) := by
  classical
  let a := Fintype.card G
  let t := Fintype.card B
  let A (i : G×G) := {z // z ∈ allowed (Finset.univ : Finset G) (Finset.univ : Finset B) i}
  let U := ∀ i, A i
  let C (f : U) := {m : Transport.Op G B // Transport.Valid m ∧ coreOf m = fun i => (f i).val}
  let X := {m : Transport.Op G B // Transport.Valid m}
  let encode (m : X) : U := fun i => ⟨coreOf m.val i, by
    have h := Transport.core_legal m.property i.1 i.2
    apply (allowed_iff _ _ i _).2
    rcases h with h|h|⟨b,h⟩
    · exact Or.inr ⟨Or.inl (Finset.mem_univ _),Or.inl h⟩
    · exact Or.inr ⟨Or.inl (Finset.mem_univ _),Or.inr h⟩
    · exact Or.inl ⟨b,Finset.mem_univ _,h⟩⟩
  let F (m : X) : Σ f : U, C f := ⟨encode m,m.val,m.property,rfl⟩
  have hF : Function.Injective F := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ f : U, C f => z.2.val) h)
  letI : Fintype U := inferInstanceAs (Fintype (∀ i, A i))
  letI (f : U) : Finite (C f) := by dsimp [C]; infer_instance
  have hA (i : G×G) : Fintype.card (A i) ≤ t+2 := by
    have h := allowed_card (Finset.univ : Finset G) (Finset.univ : Finset B) i
      (Finset.univ : Finset (G×G)) (fun i => by simp [eligible])
    simpa only [A,t,Finset.mem_univ,if_true,Finset.card_univ,Nat.card_eq_fintype_card] using h
  have hU : Nat.card U ≤ (t+2)^(a*a) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (∀ i, A i) ≤ _
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _ : G×G, (t+2) := Finset.prod_le_prod' (fun i _ => hA i)
      _ = _ := by simp [a,Fintype.card_prod]
  let M := (a+t)^(min a t*t)
  have hC (f : U) : Nat.card (C f) ≤ M :=
    completion_with_row_cover (min a t) (fun i => (f i).val) (cover_all_ranks (fun i => (f i).val))
  have hs := Nat.card_le_card_of_injective F hF
  rw [@Nat.card_sigma U C _ (fun u => inferInstanceAs (Finite (C u)))] at hs
  refine hs.trans ?_
  calc
    _ ≤ ∑ _ : U, M := Finset.sum_le_sum (fun f _ => hC f)
    _ = Nat.card U*M := by rw [Nat.card_eq_fintype_card]; simp
    _ ≤ _ := Nat.mul_le_mul_right _ hU
end MO357489.PermutationOrbits

namespace MO357489.IsomorphismCount
open scoped BigOperators
open OuterRank PermutationOrbits

theorem finite_nil_classes {S : Type} [Finite S] : Finite (NilClasses S) := by
  let N := {m : Op S // Assoc m ∧ Nil m}
  letI : Finite N := by dsimp [N,Op]; infer_instance
  exact Finite.of_surjective (fun m : N => Quotient.mk _ m) (by
    intro y; exact Quotient.inductionOn y (fun m => ⟨m,rfl⟩))
theorem finite_rank_image {n : ℕ} (t : Fin (n+1)) : Finite (RankImage t) := by
  classical
  apply Finite.of_surjective (rankToImage t)
  rintro ⟨c,m,rfl⟩
  exact ⟨m,rfl⟩

theorem sum_rank_nil_le (n : ℕ) : (∑ t : Fin (n+1), Nat.card (RankNil t)) ≤ Nat.card (NilClasses (Fin n)) := by
  letI := finite_nil_classes (S := Fin n)
  let F (p : Σ t : Fin (n+1), RankNil t) := p.2.val
  have hf : Function.Injective F := by
    intro x y h
    obtain ⟨s,x⟩ := x
    obtain ⟨t,y⟩ := y
    have he : s=t := by
      apply Fin.ext
      exact x.property.symm.trans ((congrArg squareSize h).trans y.property)
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext h)
  have h := Nat.card_le_card_of_injective F hf
  rw [@Nat.card_sigma _ _ _ (fun _ => inferInstance)] at h
  exact h

theorem global_non_nil_le_rank_sum (n : ℕ) : Nat.card (AllNonNil (Fin n)) ≤
    ∑ t : Fin (n+1), Nat.card (RankImage t) := by
  classical
  letI (t : Fin (n+1)) := finite_rank_image t
  let F (p : Σ t : Fin (n+1), RankImage t) := p.2.val
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨⟨t,m⟩,hm⟩ := covers_all_non_nil_classes n y
    exact ⟨⟨t,rankToImage t m⟩,hm⟩
  have h := Nat.card_le_card_of_surjective F hF
  rw [@Nat.card_sigma _ _ _ (fun t => inferInstanceAs (Finite (RankImage t)))] at h
  exact h

theorem outer_rank_image_weak {n : ℕ} (t : Fin (n+1)) (hn : 0 < n)
    (hL : 10^20 ≤ Real.log (n:ℝ)) (ht : ¬ Central n t.val) :
    (Nat.card (RankImage t):ℝ) ≤ 2*(n:ℝ)^n*Real.exp (-(n:ℝ)^2/20000)*Nat.card (NilClasses (Fin n)) := by
  classical
  have htN : t.val ≤ n := by omega
  let v := anchor n
  let a := n-v
  have hV := anchor_size hn hL
  let b : Fin (n+1) := ⟨v,by omega⟩
  let AS := {m : Transport.Op (Fin (n-t.val)) (Fin t.val) // Transport.Valid m}
  have hRank' : Nat.card (RankImage t) ≤ Nat.card AS := by
    apply (Nat.card_le_card_of_surjective (rankToImage t) (by
      rintro ⟨c,m,rfl⟩
      exact ⟨m,rfl⟩)).trans
    let F (x : RankSource t) : AS := ⟨x.val,x.property.1⟩
    exact Nat.card_le_card_of_injective F (fun x y h => Subtype.ext (congrArg (fun a : AS => a.val) h))
  have hRank := hRank'.trans (valid_rank_encoding_bound (G := Fin (n-t.val)) (B := Fin t.val))
  rw [Fintype.card_fin,Fintype.card_fin,Nat.sub_add_cancel htN] at hRank
  have hRankR : (Nat.card (RankImage t):ℝ) ≤ ((t.val:ℝ)+2)^((n-t.val)*(n-t.val)) *
      (n:ℝ)^(min (n-t.val) t.val*t.val) := by exact_mod_cast hRank
  have hr := hRankR.trans (outer_rank_raw_ratio hn htN hL ht)
  have hv4 : 4 ≤ b.val := hV.1
  have hden := rankNil_denominator_on_fin b hv4 hV.2.1
  letI := finite_nil_classes (S := Fin n)
  have hsub : Nat.card (RankNil b) ≤ Nat.card (NilClasses (Fin n)) :=
    Nat.card_le_card_of_injective (fun c : RankNil b => c.val) Subtype.val_injective
  have hs : (Nat.card (RankNil b):ℝ) ≤ Nat.card (NilClasses (Fin n)) := by exact_mod_cast hsub
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (a.factorial:ℝ)*(v.factorial:ℝ) ≤ (n:ℝ)^n := by
    have h₁ (m : ℕ) (hm : m ≤ n) : (m.factorial:ℝ) ≤ (n:ℝ)^m := by
      refine (show (m.factorial:ℝ) ≤ (m:ℝ)^m by exact_mod_cast Nat.factorial_le_pow m).trans ?_
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _
    calc
      _ ≤ (n:ℝ)^a*(n:ℝ)^v := mul_le_mul (h₁ a (by omega)) (h₁ v hV.2.2) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel hV.2.2]
  have hDen' : (v:ℝ)^(a*a) ≤ 2*(Nat.card (NilClasses (Fin n)):ℝ)*(n:ℝ)^n := by
    have hh := mul_le_mul hs hf (show 0 ≤ (a.factorial:ℝ)*(v.factorial:ℝ) by positivity)
      (show 0 ≤ (Nat.card (NilClasses (Fin n)):ℝ) by positivity)
    change (v:ℝ)^(a*a)/2 ≤ (Nat.card (RankNil b):ℝ)*(a.factorial:ℝ)*(v.factorial:ℝ) at hden
    nlinarith only [hh,hden]
  refine hr.trans ?_
  change (v:ℝ)^(a*a)*Real.exp (-(n:ℝ)^2/20000) ≤ _
  exact (mul_le_mul_of_nonneg_right hDen' (Real.exp_nonneg _)).trans_eq (by ring)

theorem global_non_nil_relative {n : ℕ} (hn : 0 < n) (hL : 10^20 ≤ Real.log (n:ℝ)) :
    (Nat.card (AllNonNil (Fin n)):ℝ) ≤
      (16*Real.exp (-(n:ℝ)) + Real.exp (-(n:ℝ)^2/40000))*(Nat.card (NilClasses (Fin n)):ℝ) := by
  classical
  let N := (Nat.card (NilClasses (Fin n)):ℝ)
  let D := 16*Real.exp (-(n:ℝ))
  let E := 2*(n:ℝ)^n*Real.exp (-(n:ℝ)^2/20000)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hN : 0 ≤ N := by positivity
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hRank (t : Fin (n+1)) : (Nat.card (RankImage t):ℝ) ≤ D*Nat.card (RankNil t)+E*N := by
    by_cases h : Central n t.val
    · have htN : t.val ≤ n := by omega
      obtain ⟨ht,hl⟩ := central_threshold hn hL h
      have hlo : (9/5)*(t.val:ℝ)*Real.log (t.val:ℝ) ≤ (n-t.val:ℕ) := by simpa only [Nat.cast_sub htN] using h.1
      have hhi : ((n-t.val:ℕ):ℝ) ≤ (11/5)*(t.val:ℝ)*Real.log (t.val:ℝ) := by simpa only [Nat.cast_sub htN] using h.2
      have hC := central_rank_image_relative t ht hl hlo hhi
      have ha : (n:ℝ)/2 ≤ (n-t.val:ℕ) := by
        have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ (t.val:ℝ) by positivity)
        rw [Nat.cast_sub htN] at hlo ⊢
        linarith only [hp,hlo,show (0:ℝ) ≤ t.val by positivity]
      have hh : Real.exp (-(1/100)*((n-t.val:ℕ):ℝ)*Real.log (t.val:ℝ)) ≤ Real.exp (-(n:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ ((n-t.val:ℕ):ℝ) by positivity)
        linarith only [hp,ha,hnR.le]
      have hg := (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 16 by norm_num))
      exact (hC.trans (mul_le_mul_of_nonneg_right hg (by positivity))).trans (le_add_of_nonneg_right (mul_nonneg hE hN))
    · have ho := outer_rank_image_weak t hn hL h
      exact ho.trans (le_add_of_nonneg_left (by positivity))
  have hS : (Nat.card (AllNonNil (Fin n)):ℝ) ≤ ∑ t : Fin (n+1), (Nat.card (RankImage t):ℝ) := by
    exact_mod_cast global_non_nil_le_rank_sum n
  have hSn : (∑ t : Fin (n+1), (Nat.card (RankNil t):ℝ)) ≤ N := by
    change _ ≤ (Nat.card (NilClasses (Fin n)):ℝ)
    exact_mod_cast sum_rank_nil_le n
  have hu : (∑ t : Fin (n+1), (D*Nat.card (RankNil t)+E*N)) =
      D*(∑ t : Fin (n+1), (Nat.card (RankNil t):ℝ)) + ((n:ℝ)+1)*E*N := by
    rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const]
    simp [nsmul_eq_mul,mul_assoc]
  have hO : ((n:ℝ)+1)*E ≤ Real.exp (-(n:ℝ)^2/40000) := by
    calc
      _ = 2*((n:ℝ)+1)*(n:ℝ)^n*Real.exp (-(n:ℝ)^2/20000) := by dsimp [E]; ring
      _ ≤ _ := outer_poly_overhead hn hL
  refine hS.trans ((Finset.sum_le_sum (fun t _ => hRank t)).trans ?_)
  rw [hu]
  have hO' : ((n:ℝ)+1)*E*N ≤ Real.exp (-(n:ℝ)^2/40000)*N :=
    mul_le_mul_of_nonneg_right hO hN
  calc
    _ ≤ D*N + Real.exp (-(n:ℝ)^2/40000)*N := add_le_add (mul_le_mul_of_nonneg_left hSn hD) hO'
    _ = _ := by dsimp [D,N]; ring
end MO357489.IsomorphismCount

namespace MO357489.IsomorphismCount
open Filter Topology

abbrev AllClasses (S : Type) :=
  Quotient (isoSetoid (fun m : Op S => Assoc m))

theorem isomorphic_nil_iff {S : Type} {m n : Op S} (h : Isomorphic m n) :
    Nil m ↔ Nil n := by
  obtain ⟨e,he⟩ := h
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨e v,?_⟩
    intro x y z
    have hh := congrArg e (hv (e.symm x) (e.symm y) (e.symm z))
    rwa [he,he,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  · rintro ⟨v,hv⟩
    refine ⟨e.symm v,?_⟩
    intro x y z
    apply e.injective
    rw [he,he,Equiv.apply_symm_apply,hv]

def nilForget {S : Type} : NilClasses S → AllClasses S :=
  Quotient.map (fun m => ⟨m.val,m.property.1⟩) (fun {_ _} h => h)

def nonNilForget {S : Type} : AllNonNil S → AllClasses S :=
  Quotient.map (fun m => ⟨m.val,m.property.1⟩) (fun {_ _} h => h)

theorem nilForget_injective {S : Type} : Function.Injective (@nilForget S) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro m k h
  apply Quotient.sound
  change Isomorphic m.val k.val
  let M : {m : Op S // Assoc m} := ⟨m.val,m.property.1⟩
  let K : {m : Op S // Assoc m} := ⟨k.val,k.property.1⟩
  have hh : (Quotient.mk (isoSetoid (fun m : Op S => Assoc m)) M) = Quotient.mk _ K := h
  exact Quotient.exact hh
theorem nonNilForget_injective {S : Type} : Function.Injective (@nonNilForget S) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro m k h
  apply Quotient.sound
  change Isomorphic m.val k.val
  let M : {m : Op S // Assoc m} := ⟨m.val,m.property.1⟩
  let K : {m : Op S // Assoc m} := ⟨k.val,k.property.1⟩
  have hh : (Quotient.mk (isoSetoid (fun m : Op S => Assoc m)) M) = Quotient.mk _ K := h
  exact Quotient.exact hh

theorem forget_disjoint {S : Type} (x : NilClasses S) (y : AllNonNil S) :
    nilForget x ≠ nonNilForget y := by
  refine Quotient.inductionOn₂ x y ?_
  intro m n h
  have he : Isomorphic m.val n.val := Quotient.exact h
  exact n.property.2 ((isomorphic_nil_iff he).mp m.property.2)

noncomputable def classSumEquiv (S : Type) : NilClasses S ⊕ AllNonNil S ≃ AllClasses S := by
  classical
  let f : NilClasses S ⊕ AllNonNil S → AllClasses S := Sum.elim nilForget nonNilForget
  apply Equiv.ofBijective f
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (nilForget_injective h)
    · exact (forget_disjoint x y h).elim
    · exact (forget_disjoint y x h.symm).elim
    · exact congrArg Sum.inr (nonNilForget_injective h)
  · intro y
    refine Quotient.inductionOn y ?_
    intro m
    by_cases h : Nil m.val
    · exact ⟨.inl (Quotient.mk _ ⟨m.val,m.property,h⟩),rfl⟩
    · exact ⟨.inr (Quotient.mk _ ⟨m.val,m.property,h⟩),rfl⟩

theorem finite_non_nil_classes {S : Type} [Finite S] : Finite (AllNonNil S) := by
  let N := {m : Op S // Assoc m ∧ ¬Nil m}
  letI : Finite N := by dsimp [N,Op]; infer_instance
  exact Finite.of_surjective (fun m : N => Quotient.mk _ m) (by
    intro y; exact Quotient.inductionOn y (fun m => ⟨m,rfl⟩))

theorem all_classes_card (S : Type) [Finite S] :
    Nat.card (AllClasses S) = Nat.card (NilClasses S) + Nat.card (AllNonNil S) := by
  letI := finite_nil_classes (S := S)
  letI := finite_non_nil_classes (S := S)
  rw [← Nat.card_congr (classSumEquiv S), Nat.card_sum]

theorem all_classes_positive (S : Type) [Finite S] : 0 < Nat.card (AllClasses S) := by
  letI : Nonempty (AllClasses S) := ⟨Quotient.mk _ ⟨fun x _ => x,fun _ _ _ => rfl⟩⟩
  letI := finite_nil_classes (S := S)
  letI := finite_non_nil_classes (S := S)
  letI : Finite (AllClasses S) := Finite.of_equiv _ (classSumEquiv S)
  letI : Fintype (AllClasses S) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos

/-- MO-357489. The proportion, counting each isomorphism class of finite
semigroups once, having a single value for all triple products tends to one. -/
theorem mo357489_exact :
    Tendsto (fun n : ℕ => (Nat.card (NilClasses (Fin n)):ℝ)/Nat.card (AllClasses (Fin n)))
      atTop (𝓝 1) := by
  let Y (n : ℕ) := (Nat.card (AllNonNil (Fin n)):ℝ)/Nat.card (AllClasses (Fin n))
  let E (n : ℕ) := 16*Real.exp (-(n:ℝ)) + Real.exp (-(n:ℝ)^2/40000)
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLg : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hN
  have hL : ∀ᶠ n : ℕ in atTop, (10:ℝ)^20 ≤ Real.log (n:ℝ) :=
    (tendsto_atTop.1 hLg) _
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := Filter.eventually_atTop.2 ⟨1,fun n h => by omega⟩
  have hE : Tendsto E atTop (𝓝 0) := by
    have e₁ := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hN)
    have hSq : Tendsto (fun n : ℕ => (n:ℝ)^2/40000) atTop atTop := by
      apply tendsto_atTop_mono' atTop _ hN
      refine Filter.eventually_atTop.2 ⟨40000,?_⟩
      intro n hn
      have hh : (40000:ℝ) ≤ n := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right hh (show 0 ≤ (n:ℝ) by positivity)
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<40000)).mpr
      nlinarith only [hmul]
    have e₂ := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hSq)
    have e₂' : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)^2/40000)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_div] using e₂
    have e₁' : Tendsto (fun n : ℕ => 16*Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using (tendsto_const_nhds (x := (16:ℝ))).mul e₁
    simpa only [zero_add,E] using e₁'.add e₂'
  have hY : Tendsto Y atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun n => by dsimp [Y]; positivity)) _ hE
    filter_upwards [hL,hpos] with n hl hn
    have h := global_non_nil_relative hn hl
    have hAll : (0:ℝ) < Nat.card (AllClasses (Fin n)) := by
      exact_mod_cast all_classes_positive (Fin n)
    have hNil : (Nat.card (NilClasses (Fin n)):ℝ) ≤ Nat.card (AllClasses (Fin n)) := by
      rw [all_classes_card]
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    apply (div_le_iff₀ hAll).mpr
    exact h.trans (mul_le_mul_of_nonneg_left hNil (by positivity))
  have he (n : ℕ) : (Nat.card (NilClasses (Fin n)):ℝ)/Nat.card (AllClasses (Fin n)) = 1-Y n := by
    have hAll : (Nat.card (AllClasses (Fin n)):ℝ) ≠ 0 := by
      exact_mod_cast (all_classes_positive (Fin n)).ne'
    have hh : (Nat.card (NilClasses (Fin n)):ℝ)/Nat.card (AllClasses (Fin n)) + Y n = 1 := by
      change (Nat.card (NilClasses (Fin n)):ℝ)/Nat.card (AllClasses (Fin n)) +
        (Nat.card (AllNonNil (Fin n)):ℝ)/Nat.card (AllClasses (Fin n)) = 1
      rw [← add_div,← Nat.cast_add,← all_classes_card,div_self hAll]
    linarith only [hh]
  simpa only [sub_zero,← he] using (tendsto_const_nhds (x := (1:ℝ))).sub hY

end MO357489.IsomorphismCount


-- Credit: @AbelCz. AI assistance: OpenAI Dot.
theorem solution : Tendsto (fun n : ℕ => (classes n Nil3 : ℝ) / classes n Assoc) atTop (𝓝 1) := by
  exact MO357489.IsomorphismCount.mo357489_exact
