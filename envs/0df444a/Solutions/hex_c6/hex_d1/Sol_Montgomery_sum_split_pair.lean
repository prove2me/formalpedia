-- Prove2me | solution 1 for Montgomery.sum_split_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:31:10.652659+00:00
-- url     : https://prove2.me/submissions/2044b3fd-0bf3-4ca5-ad5b-85c39522f9a6

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (S : Finset V) (f : V → ℝ) {p q : V} (hpq : p ≠ q) :
    ∑ w ∈ S, f w = ind (p ∈ S) * f p + ind (q ∈ S) * f q +
      ∑ w ∈ S with w ≠ p ∧ w ≠ q, f w := by
  rw [← sum_filter_add_sum_filter_not S (fun w => w ≠ p ∧ w ≠ q)]
  have e : (S.filter fun w => ¬ (w ≠ p ∧ w ≠ q)) = S.filter (· = p) ∪ S.filter (· = q) := by
    ext w
    simp only [mem_filter, mem_union]
    tauto
  have hdisj : Disjoint (S.filter (· = p)) (S.filter (· = q)) := by
    rw [disjoint_left]
    intro w h1 h2
    exact hpq ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hp' : ∑ w ∈ S.filter (· = p), f w = ind (p ∈ S) * f p := by
    rw [filter_eq' S p]
    by_cases hp : p ∈ S <;> simp [hp, ind]
  have hq' : ∑ w ∈ S.filter (· = q), f w = ind (q ∈ S) * f q := by
    rw [filter_eq' S q]
    by_cases hq : q ∈ S <;> simp [hq, ind]
  rw [e, sum_union hdisj, hp', hq']
  ring
end Montgomery
