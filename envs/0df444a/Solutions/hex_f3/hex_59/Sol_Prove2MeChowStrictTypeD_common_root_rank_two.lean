-- Prove2me | solution 1 for Prove2MeChowStrictTypeD.common_root_rank_two
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:31:14.98471+00:00
-- url     : https://prove2.me/submissions/1273cc6b-5bcb-433b-a6db-90d9201f5556

import Mathlib
import Definitions.hex_c0.hex_c7.Def_Prove2MeChowStrictTypeD

open Prove2MeChowStrictTypeD Polynomial

def chowG (n : ℕ) (x : Equiv.Perm (Fin n) × Signs n) : Bool × ℕ :=
  (decide (Even ((Finset.univ.filter (fun i => x.2 i)).card)), descentNumber x.1 x.2)

noncomputable def chowF (b : Bool × ℕ) : Polynomial ℝ := if b.1 then X ^ b.2 else 0

lemma chow_eq (n : ℕ) : eulerian n = ∑ x : Equiv.Perm (Fin n) × Signs n, chowF (chowG n x) := by
  unfold eulerian chowF chowG
  rw [Fintype.sum_prod_type]
  simp


lemma chow_comp (n : ℕ) : eulerian n = ∑ b ∈ Finset.univ.image (chowG n),
    (Finset.univ.filter (fun x => chowG n x = b)).card • chowF b := by
  rw [chow_eq, Finset.sum_comp]

lemma chow_img2 : Finset.univ.image (chowG 2) =
    {(true,0),(true,1),(true,2),(false,0),(false,1),(false,2)} := by decide
lemma chow_img3 : Finset.univ.image (chowG 3) =
    {(true,0),(true,1),(true,2),(true,3),(false,0),(false,1),(false,2),(false,3)} := by decide

lemma c20 : (Finset.univ.filter (fun x => chowG 2 x = (true,0))).card = 1 := by decide
lemma c21 : (Finset.univ.filter (fun x => chowG 2 x = (true,1))).card = 2 := by decide
lemma c22 : (Finset.univ.filter (fun x => chowG 2 x = (true,2))).card = 1 := by decide
lemma c30 : (Finset.univ.filter (fun x => chowG 3 x = (true,0))).card = 1 := by decide
lemma c31 : (Finset.univ.filter (fun x => chowG 3 x = (true,1))).card = 11 := by decide
lemma c32 : (Finset.univ.filter (fun x => chowG 3 x = (true,2))).card = 11 := by decide
lemma c33 : (Finset.univ.filter (fun x => chowG 3 x = (true,3))).card = 1 := by decide

theorem solution : eulerian 2=(Polynomial.X+1)^2 ∧ (eulerian 3).IsRoot (-1) := by
  constructor
  · rw [chow_comp, chow_img2]
    simp [Finset.sum_insert, chowF, c20, c21, c22]
    ring
  · rw [Polynomial.IsRoot, chow_comp, chow_img3]
    simp [Finset.sum_insert, chowF, c30, c31, c32, c33]
    norm_num
