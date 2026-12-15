-- Prove2me | solution 1 for Erdos128.statement_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:41.956259+00:00
-- url     : https://prove2.me/submissions/95b69b73-47d9-4d68-9ea4-e66e21daae7b

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

section
namespace Erdos128

open SimpleGraph

/-- Induced edge counts are monotone in the graph. -/
theorem induce_edgeSet_ncard_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (s : Set V) : (G.induce s).edgeSet.ncard ≤ (H.induce s).edgeSet.ncard := by
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  exact edgeSet_mono (comap_monotone _ hGH)

/-- Being dense on halves is preserved by adding edges. -/
theorem DenseOnHalves.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (hG : DenseOnHalves G) : DenseOnHalves H := fun s hs =>
  lt_of_lt_of_le (hG s hs) (Nat.mul_le_mul_left _ (induce_edgeSet_ncard_mono hGH s))

/-- On a finite vertex type, every triangle-free graph lies below a maximal triangle-free
graph (one where adding any edge creates a triangle). -/
theorem exists_maximal_cliqueFree {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) :
    ∃ H, G ≤ H ∧ H.CliqueFree 3 ∧ ∀ H', H ≤ H' → H'.CliqueFree 3 → H' = H := by
  obtain ⟨H, hGH, hH⟩ :=
    (Set.toFinite {H : SimpleGraph V | H.CliqueFree 3}).exists_le_maximal (a := G) hG
  exact ⟨H, hGH, hH.prop, fun H' hHH' hH' => (hH.eq_of_le hH' hHH').symm⟩

end Erdos128
end

open Erdos128
open SimpleGraph
theorem solution
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ H', G ≤ H' → H'.CliqueFree 3 → H' = G) → ¬ DenseOnHalves G) :
    Statement := by
  intro V _ G hdense hfree
  obtain ⟨H, hGH, hH, hmax⟩ := exists_maximal_cliqueFree G hfree
  exact h V H hH hmax (DenseOnHalves.mono hGH hdense)
