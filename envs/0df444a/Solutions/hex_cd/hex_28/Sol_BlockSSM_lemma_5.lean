-- Prove2me | solution 1 for BlockSSM.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:11:17.838317+00:00
-- url     : https://prove2.me/submissions/1916e9da-eef8-43b1-9783-b5028dc4dbc8

import Mathlib
import Definitions.hex_f0.hex_09.Def_BlockSSM_Tracker_Tracks
import Definitions.hex_9e.hex_e0.Def_BlockSSM_Tracker_transMonoid

universe u

open BlockSSM

namespace P2M_cd28fb4a

variable {G : Type u} [Group G] {b : ℕ∞} (T : Tracker G b)

/-- The word map as a single affine map on `State T.n`. -/
noncomputable def wordMapAffine (s : List G) : State T.n →ᵃ[ℂ] State T.n :=
  s.foldl (fun acc g => (T.stepAffine g).comp acc) (AffineMap.id ℂ (State T.n))

theorem foldl_affine_apply (s : List G) (acc : State T.n →ᵃ[ℂ] State T.n) (h : State T.n) :
    (s.foldl (fun acc g => (T.stepAffine g).comp acc) acc) h
      = s.foldl (fun x g => T.step g x) (acc h) := by
  induction s generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, AffineMap.comp_apply, T.stepAffine_apply]

theorem wordMapAffine_apply (s : List G) (h : State T.n) :
    wordMapAffine T s h = T.wordMap s h := by
  rw [wordMapAffine, foldl_affine_apply]
  rfl

/-- `wordMap` sends the reachable set into itself. -/
theorem wordMap_mem_reach (s : List G) {r : State T.n} (hr : r ∈ T.reach) :
    T.wordMap s r ∈ T.reach := by
  obtain ⟨t, rfl⟩ := hr
  refine ⟨t ++ s, ?_⟩
  show T.wordMap (t ++ s) T.h₀ = T.wordMap s (T.wordMap t T.h₀)
  simp only [Tracker.wordMap, List.foldl_append]

theorem h0_mem_reach : T.h₀ ∈ T.reach := ⟨[], rfl⟩

/-- Two word restrictions agreeing on the reachable set are equal on the hull. -/
theorem wordRes_eq_of_eqOn_reach (s s' : List G)
    (h : ∀ r ∈ T.reach, T.wordMap s r = T.wordMap s' r) :
    T.wordRes s = T.wordRes s' := by
  have hEq : Set.EqOn (wordMapAffine T s) (wordMapAffine T s') T.reach := by
    intro r hr
    rw [wordMapAffine_apply, wordMapAffine_apply]
    exact h r hr
  have hspan : Set.EqOn (wordMapAffine T s) (wordMapAffine T s') (affineSpan ℂ T.reach) :=
    AffineMap.eqOn_affineSpan hEq
  funext x
  apply Subtype.ext
  show T.wordMap s x.1 = T.wordMap s' x.1
  rw [← wordMapAffine_apply, ← wordMapAffine_apply]
  exact hspan x.2

/-- Every element of the transition monoid sends reachable points to reachable points. -/
theorem mem_reach_of_mem (x : Function.End T.hull) (hx : x ∈ T.transMonoid) (r : State T.n)
    (hr : r ∈ T.reach) :
    ((x ⟨r, subset_affineSpan ℂ T.reach hr⟩ : T.hull) : State T.n) ∈ T.reach := by
  obtain ⟨s, rfl⟩ := hx
  exact wordMap_mem_reach T s hr

/-- The transition monoid is finite. -/
theorem finite_transMonoid (hf : T.IsFiniteState) : Finite T.transMonoid := by
  haveI : Finite T.reach := hf.to_subtype
  refine Finite.of_injective
    (β := T.reach → T.reach)
    (fun x r => ⟨((x.1 ⟨r.1, subset_affineSpan ℂ T.reach r.2⟩ : T.hull) : State T.n),
        mem_reach_of_mem T x.1 x.2 r.1 r.2⟩) ?_
  intro x y hxy
  apply Subtype.ext
  obtain ⟨s, hs⟩ := x.2
  obtain ⟨s', hs'⟩ := y.2
  rw [← hs, ← hs']
  apply wordRes_eq_of_eqOn_reach
  intro r hr
  have h1 := congrArg Subtype.val (congrFun hxy ⟨r, hr⟩)
  dsimp only at h1
  rw [← hs, ← hs'] at h1
  exact h1

/-- The value of the decoder on `F_s(h₀)`. -/
theorem dec_wordRes (ht : T.Tracks) (s : List G) (h0h : T.h₀ ∈ T.hull) :
    T.dec ((T.wordRes s ⟨T.h₀, h0h⟩ : T.hull).1) = wordProd s :=
  ht s

end P2M_cd28fb4a

theorem solution {G : Type u} [Group G] [Finite G] {b : ℕ∞} (T : Tracker G b) (ht : T.Tracks)
    (hf : T.IsFiniteState) :
    Finite T.transMonoid ∧ ∃ p : T.transMonoid →* G, Function.Surjective p ∧
      ∀ s : List G, p (T.wordElt s) = wordProd s := by
  have h0h : T.h₀ ∈ T.hull := subset_affineSpan ℂ T.reach (P2M_cd28fb4a.h0_mem_reach T)
  refine ⟨P2M_cd28fb4a.finite_transMonoid T hf,
    { toFun := fun F => T.dec ((F.1 ⟨T.h₀, h0h⟩ : T.hull).1)
      map_one' := ?_
      map_mul' := ?_ }, ?_, ?_⟩
  · -- map_one'
    show T.dec (((1 : T.transMonoid).1 ⟨T.h₀, h0h⟩ : T.hull).1) = 1
    exact ht []
  · -- map_mul'
    intro F F'
    obtain ⟨s, hs⟩ := F.2
    obtain ⟨s', hs'⟩ := F'.2
    have e1 : T.dec ((F.1 ⟨T.h₀, h0h⟩ : T.hull).1) = wordProd s := by
      rw [← hs]; exact P2M_cd28fb4a.dec_wordRes T ht s h0h
    have e2 : T.dec ((F'.1 ⟨T.h₀, h0h⟩ : T.hull).1) = wordProd s' := by
      rw [← hs']; exact P2M_cd28fb4a.dec_wordRes T ht s' h0h
    have e3 : T.dec (((F * F').1 ⟨T.h₀, h0h⟩ : T.hull).1) = wordProd (s' ++ s) := by
      have key : (F * F').1 = T.wordRes (s' ++ s) := by
        rw [Submonoid.coe_mul, ← hs, ← hs']
        funext x; apply Subtype.ext
        show T.wordMap s (T.wordMap s' x.1) = T.wordMap (s' ++ s) x.1
        simp only [Tracker.wordMap, List.foldl_append]
      rw [key]; exact P2M_cd28fb4a.dec_wordRes T ht (s' ++ s) h0h
    show T.dec (((F * F').1 ⟨T.h₀, h0h⟩ : T.hull).1) = _
    rw [e3, e1, e2, wordProd, wordProd, wordProd, List.reverse_append, List.prod_append]
  · -- surjective
    intro g
    refine ⟨T.wordElt [g], ?_⟩
    show T.dec ((T.wordRes [g] ⟨T.h₀, h0h⟩ : T.hull).1) = g
    rw [P2M_cd28fb4a.dec_wordRes T ht [g] h0h]
    simp [wordProd]
  · -- last clause
    intro s
    show T.dec ((T.wordRes s ⟨T.h₀, h0h⟩ : T.hull).1) = wordProd s
    exact P2M_cd28fb4a.dec_wordRes T ht s h0h
