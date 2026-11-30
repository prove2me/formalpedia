-- Prove2me | Theorems.hex_3a.hex_51.Thm_PaperI_Split_ofEquiv_exists_triMap_mixed
-- name    : PaperI.Split.ofEquiv.exists_triMap_mixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:49:40.495291+00:00
-- url     : https://prove2.me/theorems/3a515e73-a6dd-4a83-9632-208ff7d973d6
-- title:
--   of Equiv: exists tri Map mixed
-- statement:
--   The of Equiv construction uses the exists tri Map mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L334-L342
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L334-L342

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
omit [Fintype V]

theorem PaperI.Split.ofEquiv.exists_triMap_mixed {v : Fin m} {x y : Fin p} (hxy : x ≠ y)
    (hx : G.Adj (E (Sum.inr v)) (E (Sum.inl x))) (hy : G.Adj (E (Sum.inr v)) (E (Sum.inl y))) :
    ∃ T, triMap G E T = {E (Sum.inr v), E (Sum.inl x), E (Sum.inl y)} := by sorry
