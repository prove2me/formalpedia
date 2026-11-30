-- Prove2me | Theorems.hex_27.hex_7f.Thm_PaperI_Split_ofEquiv_Phi_eq
-- name    : PaperI.Split.ofEquiv.Phi_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:49:58.655076+00:00
-- url     : https://prove2.me/theorems/277fbb4d-bc22-4d72-8210-bb0c2436f8c9
-- title:
--   of Equiv: Phi eq
-- statement:
--   The of Equiv construction uses the Phi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L464-L465
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L464-L465

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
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
include hcl hind

theorem PaperI.Split.ofEquiv.Phi_eq : (Split.ofEquiv G E).Phi = (G.edgeFinset.card : ℝ) - 2 * fracPackingNumber G := by sorry
