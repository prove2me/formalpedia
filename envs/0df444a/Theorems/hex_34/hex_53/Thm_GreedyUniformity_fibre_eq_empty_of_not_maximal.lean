-- Prove2me | Theorems.hex_34.hex_53.Thm_GreedyUniformity_fibre_eq_empty_of_not_maximal
-- name    : GreedyUniformity.fibre_eq_empty_of_not_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:57.285489+00:00
-- url     : https://prove2.me/theorems/3453c045-cd22-532e-9fb4-5437ef88f531
-- title:
--   Greedy Uniformity: fibre eq empty of not maximal
-- statement:
--   The Greedy Uniformity construction uses the fibre eq empty of not maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L121-L131
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L121-L131

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.fibre_eq_empty_of_not_maximal (G : SimpleGraph V) {I : Finset V}
    (hI : ¬ IsMaximalIndependent G I) : fibre G I = ∅ := by sorry
