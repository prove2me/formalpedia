-- Prove2me | Theorems.hex_23.hex_03.Thm_PaperI_Split_ofEquiv_triMap_surj
-- name    : PaperI.Split.ofEquiv.triMap_surj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:49:52.679531+00:00
-- url     : https://prove2.me/theorems/23033d07-6c3c-4499-a382-5d2dadb044eb
-- title:
--   of Equiv: tri Map surj
-- statement:
--   The of Equiv construction uses the tri Map surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L345-L364
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L345-L364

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
include hind

theorem PaperI.Split.ofEquiv.triMap_surj {t : Finset V} (ht : t ∈ G.cliqueFinset 3) : ∃ T, triMap G E T = t := by sorry
