-- Prove2me | solution 1 for Montgomery.termA_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:35:33.934267+00:00
-- url     : https://prove2.me/submissions/14bc1ab8-da2b-44a5-a1e8-e5973da93f45

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Theorems.hex_d9.hex_f4.Thm_Montgomery_inTransversal_iff

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (j : Fin r) (u : V) (p : (Fin r → V) × ℝ) :
    termA j u p = p.2 * ind (u ∈ (univ.erase j).image p.1) := by
  unfold termA ind
  by_cases h : InTransversal j p.1 u
  · rw [if_pos h, if_pos (inTransversal_iff.1 h), mul_one]
  · rw [if_neg h, if_neg (mt inTransversal_iff.2 h), mul_zero]
end Montgomery
