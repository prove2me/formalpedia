-- Prove2me | solution 1 for Falmagne.pathFlow_eq_rankingEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:27:57.17999+00:00
-- url     : https://prove2.me/submissions/9a55a3e5-bed7-4a8e-bf29-f1477aa645ab

module
public import Definitions.hex_e9.hex_af.Def_EconomicsNextProof_Path
public import Definitions.hex_89.hex_55.Def_EconomicsNextProof_Representation
public import Definitions.hex_f2.hex_97.Def_EconomicsNextProof_PathChoice
public import Theorems.hex_2e.hex_53.Thm_Falmagne_pathFlow_eq_lowerContour
public import Theorems.hex_27.hex_70.Thm_Falmagne_mem_lowerContour
public import Theorems.hex_03.hex_61.Thm_Falmagne_pathFlow_cons
public import Theorems.hex_0a.hex_4a.Thm_Falmagne_pathFlow_nil
public import Theorems.hex_63.hex_f9.Thm_Falmagne_rankingEdge_eq_zero_of_not_mem
public import Theorems.hex_63.hex_b4.Thm_Falmagne_ranking_mem
public import Theorems.hex_11.hex_70.Thm_Falmagne_self_mem_lowerContour
attribute [local simp] Falmagne.mem_lowerContour
attribute [local simp] Falmagne.pathFlow_cons
attribute [local simp] Falmagne.pathFlow_nil
attribute [local simp] Falmagne.rankingEdge_eq_zero_of_not_mem



set_option autoImplicit true
@[expose] public section
public section
open Falmagne
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {l : List X} {x y : X} {A : Finset X}
namespace Falmagne
theorem _root_.solution (hl : IsRanking l) :
    pathFlow l x A = rankingEdge l x A := by
  rw [pathFlow_eq_lowerContour hl.1 (ranking_mem hl x)]
  unfold rankingEdge
  by_cases hA : A = lowerContour l x
  · subst A
    simp [self_mem_lowerContour hl x]
  · simp [hA]
end Falmagne
