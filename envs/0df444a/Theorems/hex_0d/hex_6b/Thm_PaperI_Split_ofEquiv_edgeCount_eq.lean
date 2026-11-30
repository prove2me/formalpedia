-- Prove2me | Theorems.hex_0d.hex_6b.Thm_PaperI_Split_ofEquiv_edgeCount_eq
-- name    : PaperI.Split.ofEquiv.edgeCount_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:55:05.99088+00:00
-- url     : https://prove2.me/theorems/0d6b12ce-14f5-46b4-a197-39643b1a4644
-- title:
--   of Equiv: edge Count eq
-- statement:
--   The of Equiv construction uses the edge Count eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L380-L401
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L380-L401

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
omit [DecidableEq V]
include hcl hind

theorem PaperI.Split.ofEquiv.edgeCount_eq : (Split.ofEquiv G E).edgeCount = G.edgeFinset.card := by sorry
