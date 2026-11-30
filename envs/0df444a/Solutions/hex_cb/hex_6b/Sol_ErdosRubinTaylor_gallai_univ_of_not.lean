-- Prove2me | solution 1 for ErdosRubinTaylor.gallai_univ_of_not
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:16:55.323327+00:00
-- url     : https://prove2.me/submissions/a9c5b226-f685-4f6e-8692-d91f0123aae3

module
public import Mathlib
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} [Fintype V]
omit [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution (G : SimpleGraph V)
    (h : ¬ ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n)) : Gallai G Set.univ := by
  intro S _ h3 h2
  by_cases hK : IsCliqueOn G S
  · exact Or.inl hK
  · right
    by_contra hC
    push Not at hC
    exact h ⟨S, h3, h2, hK, hC⟩
end ErdosRubinTaylor
