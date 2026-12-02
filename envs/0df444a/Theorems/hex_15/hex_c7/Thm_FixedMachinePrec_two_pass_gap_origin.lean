-- Prove2me | Theorems.hex_15.hex_c7.Thm_FixedMachinePrec_two_pass_gap_origin
-- name    : FixedMachinePrec.two_pass_gap_origin
-- status  : Proved
-- author  : @kj
-- created : 2026-12-02T09:22:10.771505+00:00
-- url     : https://prove2.me/theorems/15c7f474-d8e8-521e-bf9a-09968aac93e0
-- title:
--   Identify the two sources of gaps after merging both mark lists
-- statement:
--   After a two-pass splice, each input-time gap is exactly one of two kinds: an interval of consecutive first-pass positions read in reverse order, or an interval of consecutive second-pass positions, including its final interval to the center. The result carries arbitrary edge certificates on both chains and recovers the exact job set in its native frame.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem two_pass_gap_origin {N : ℕ} (V U : List (Finset (Fin N))) (v : ℕ) (vp : 1 ≤ v) (vh : v ≤ V.length) (ulen : U.length=V.length-v)
    (first second : List ℕ) (last : ℕ) (ord : (0::first).Pairwise (· < ·)) (ord₂ : (0::second).Pairwise (· < ·))
    (end₁ : (0::first).getLast?=some v) (end₂ : (0::second).getLast?=some last) (lim : ∀ j ∈ second, j ≤ U.length)
    (R T : ℕ → ℕ → Prop) (w₁ : (0::first).IsChain R) (w₂ : (0::second).IsChain T) :
    let s := U ++ (V.take v).reverse
    let ts := second ++ first.reverse.map (fun j => V.length+1-j)
    ∀ X∈gaps s ts,
      (∃ a b, a < b ∧ b ≤ v ∧ R a b ∧ X = slotsBetween V a b) ∨
      (∃ a b, a < b ∧ b ≤ U.length+1 ∧ ((b ≤ U.length ∧ T a b) ∨ (a=last ∧ b=U.length+1)) ∧ X=slotsBetween U a b) := by sorry

end FixedMachinePrec
