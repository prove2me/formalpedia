-- Prove2me | Theorems.hex_20.hex_e7.Thm_GreedyUniformity_erase_eq_inter_nonneighbors_of_extension
-- name    : GreedyUniformity.erase_eq_inter_nonneighbors_of_extension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:03.349023+00:00
-- url     : https://prove2.me/theorems/20e7ac81-daca-5192-8eb7-9be73e49176c
-- title:
--   Greedy Uniformity: erase eq inter nonneighbors of extension
-- statement:
--   The Greedy Uniformity construction uses the erase eq inter nonneighbors of extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L101-L136
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L101-L136

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.erase_eq_inter_nonneighbors_of_extension (G : SimpleGraph V)
    {S I K : Finset V} {z : V}
    (hI : IsMaximalIndependentOn G S I) (hz : z ∈ I)
    (hK : IsMaximalIndependentOn G (S.erase z) K)
    (hsub : I.erase z ⊆ K) :
    I.erase z = K ∩ nonneighborsIn G (S.erase z) z := by sorry
