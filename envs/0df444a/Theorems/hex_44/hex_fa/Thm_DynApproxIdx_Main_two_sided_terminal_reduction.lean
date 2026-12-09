-- Prove2me | Theorems.hex_44.hex_fa.Thm_DynApproxIdx_Main_two_sided_terminal_reduction
-- name    : DynApproxIdx.Main.two_sided_terminal_reduction
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:36:03.193429+00:00
-- url     : https://prove2.me/theorems/44fa6938-ea16-559a-be39-2ef4884b553a
-- title:
--   Reduction of two-sided approximate matching to deletion-only rectangle reporting
-- statement:
--   Given one-sided terminal coordinates and interval queries realizing the two one-sided costs, rectangle queries on the paired terminal copies report precisely the live identifiers whose costs sum to at most k. Deleting the precomputed list of copies gives a valid range-report operation sequence and removes exactly that ID. A c^i one-sided multiplicity bound becomes (k+1)c^k. One-sided work bounds with factorial denominators convolve to the corresponding bound with twice the base.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, proof of Corollary 6.10.

import Definitions.hex_1d.hex_ad.Def_DynApproxIdx_Main_TwoSidedTerminals

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.TerminalPairs
open scoped BigOperators

theorem two_sided_terminal_reduction (ids : List ℕ) (live : Set ℕ) (k : ℕ)
    (left right : ℕ → ℕ → List ℕ) (L R : ℕ → List Window)
    (a b : ℕ → Option ℕ)
    (lspec : ∀ i≤k, ∀ id∈ids, (axisHits (left i id) (L i)).Nonempty ↔ affordable (a id) i)
    (rspec : ∀ i≤k, ∀ id∈ids, (axisHits (right i id) (R i)).Nonempty ↔ affordable (b id) i) :
    (∀ id, (∃ i≤k, id∈answers (points ids (left i) (right (k-i))) live (L i) (R (k-i))) ↔
      id∈ids ∧ id∈live ∧ joint (a id) (b id) k) ∧
    (∀ pts id, id∈live → RRValidFrom (active pts live) ((copyIndices pts id).map RROp.del) ∧
      ((copyIndices pts id).map RROp.del).foldl (fun (T : Set ℕ) o => o.apply T) (active pts live) =
        active pts (live \ {id})) ∧
    (∀ id (c : ℕ),
      (∀ i≤k, (axisHits (left i id) (L i)).card ≤ c^i) →
      (∀ i≤k, (axisHits (right i id) (R i)).card ≤ c^i) →
      ∑ i ∈ Finset.range (k+1), (rowHits (left i id) (right (k-i) id) (L i) (R (k-i))).card
        ≤ (k+1)*c^k) ∧
    (∀ (f g : ℕ → ℕ) (u v z : ℝ), 0≤u → 0≤z →
      (∀ i≤k, (f i : ℝ) ≤ u*axisWork i z) → (∀ i≤k, (g i : ℝ) ≤ v*axisWork i z) →
      (↑(∑ i ∈ Finset.range (k+1), f i * g (k-i)) : ℝ) ≤ u*v*axisWork k (2*z)) := by sorry
end DynApproxIdx.Main
