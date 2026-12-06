-- Prove2me | solution 1 for PvsNP.zero_drift_compressed_route_visits_exact_subset_sums
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:20.827362+00:00
-- url     : https://prove2.me/submissions/4fe37b95-c3df-4570-bcd7-217f3c8a9eca

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.CompressedTranslationVisit

/-- Record the locations of a marker while applying a word of signed
translations, including the starting location. -/
def seen (start : ℤ) (moves : List ℤ) : Set ℤ :=
  {x | x ∈ moves.scanl (· + ·) start}

theorem seen_append (start : ℤ) (first second : List ℤ) :
    seen start (first ++ second) =
      seen start first ∪ seen (start + first.sum) second := by
  induction first generalizing start with
  | nil =>
    ext x
    change x ∈ second.scanl (· + ·) start ↔ x ∈ [start] ∨
      x ∈ second.scanl (· + ·) (start + 0)
    simp only [add_zero, List.mem_singleton]
    have hstart : start ∈ second.scanl (· + ·) start := by
      cases second <;> simp
    exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hstart) id⟩
  | cons first tail ih =>
    have reduced (start : ℤ) (moves : List ℤ) :
        seen start (first :: moves) = {start} ∪ seen (start + first) moves := by
      ext x
      simp [seen, List.scanl_cons]
    rw [List.cons_append, reduced, reduced, ih, List.sum_cons, add_assoc, Set.union_assoc]

/-- The first recursive excursion is repeated after adding the new
weight, then the marker returns. The two copies can share a grammar rule. -/
def route : List ℤ → List ℤ
  | [] => []
  | weight :: rest => route rest ++ [weight] ++ route rest ++ [-weight]

theorem route_returns (weights : List ℤ) : (route weights).sum = 0 := by
  induction weights with
  | nil => rfl
  | cons weight tail ih =>
    simp [route, ih]

def subsetLocations (start : ℤ) : List ℤ → Set ℤ
  | [] => {start}
  | weight :: tail => subsetLocations start tail ∪ subsetLocations (start+weight) tail

theorem start_in_subset (start : ℤ) (weights : List ℤ) :
    start ∈ subsetLocations start weights := by
  induction weights with
  | nil => rfl
  | cons weight tail ih => exact Or.inl ih

/-- Existential marker observations of a compressed translation route
are exactly a subset-sum query, even though the endpoint is the start. -/
theorem seen_route (start : ℤ) (weights : List ℤ) :
    seen start (route weights) = subsetLocations start weights := by
  induction weights generalizing start with
  | nil => simp [seen, route, subsetLocations]

  | cons weight rest ih =>
    change seen start (route rest ++ [weight] ++ route rest ++ [-weight]) =
      subsetLocations start rest ∪ subsetLocations (start+weight) rest
    conv_lhs => simp only [seen_append, route_returns, List.sum_cons, List.sum_nil,
      add_zero, zero_add, List.sum_append]
    rw [ih, ih]
    ext x
    have h₁ : x = start → x ∈ subsetLocations start rest := fun e =>
      e.symm ▸ start_in_subset start rest
    have h₂ : x = start + weight → x ∈ subsetLocations (start+weight) rest := fun e =>
      e.symm ▸ start_in_subset (start+weight) rest
    simp only [Set.mem_union, seen, Set.mem_ofPred_eq, List.scanl_cons, List.scanl_nil,
      List.mem_cons, List.not_mem_nil, or_false, add_neg_cancel_right]
    tauto

end PvsNP.CompressedTranslationVisit

theorem solution (weights : List ℤ) :
    let moves := weights.foldr (fun w rest => rest ++ [w] ++ rest ++ [-w]) []
    let sums := weights.foldr (fun w (rest : Set ℤ) => rest ∪ {x | x-w ∈ rest}) ({0} : Set ℤ)
    moves.sum = 0 ∧ ({x | x ∈ moves.scanl (· + ·) 0} : Set ℤ) = sums := by
  dsimp only
  open PvsNP.CompressedTranslationVisit in
  have moves (ws : List ℤ) : ws.foldr (fun w rest => rest ++ [w] ++ rest ++ [-w]) [] = route ws := by
    induction ws with
    | nil => rfl
    | cons w rest ih => simp only [List.foldr_cons, ih, route]
  have sums (ws : List ℤ) (start : ℤ) :
      PvsNP.CompressedTranslationVisit.subsetLocations start ws =
        {x | x - start ∈ ws.foldr (fun w (rest : Set ℤ) =>
          rest ∪ {y | y - w ∈ rest}) ({0} : Set ℤ)} := by
    induction ws generalizing start with
    | nil =>
      ext x
      change x = start ↔ x - start = 0
      exact sub_eq_zero.symm
    | cons w rest ih =>
      rw [PvsNP.CompressedTranslationVisit.subsetLocations, ih, ih, List.foldr_cons]
      ext x
      let smaller := rest.foldr (fun w (s : Set ℤ) => s ∪ {y | y - w ∈ s}) ({0} : Set ℤ)
      change (x - start ∈ smaller ∨ x - (start+w) ∈ smaller) ↔
        (x-start ∈ smaller ∨ x-start-w ∈ smaller)
      rw [sub_sub]
  rw [moves]
  refine ⟨PvsNP.CompressedTranslationVisit.route_returns weights, ?_⟩
  change PvsNP.CompressedTranslationVisit.seen 0
      (PvsNP.CompressedTranslationVisit.route weights) = _
  rw [PvsNP.CompressedTranslationVisit.seen_route, sums]
  ext x
  simp only [Set.mem_ofPred_eq, sub_zero]
