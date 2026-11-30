-- Prove2me | solution 1 for Montgomery.mem_liftF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:58:01.635281+00:00
-- url     : https://prove2.me/submissions/e2cd8261-a489-4b97-b2c9-3f6fa3808c4f

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}
namespace Montgomery
theorem _root_.solution {T : Finset {x // x ∈ U}} {x : V} :
    x ∈ liftF U T ↔ ∃ h : x ∈ U, (⟨x, h⟩ : {x // x ∈ U}) ∈ T := by
  simp only [liftF, mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨h, hT⟩
    exact ⟨_, hT, rfl⟩
end Montgomery
