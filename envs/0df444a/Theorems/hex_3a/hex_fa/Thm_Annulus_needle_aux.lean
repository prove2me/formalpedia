-- Prove2me | Theorems.hex_3a.hex_fa.Thm_Annulus_needle_aux
-- name    : Annulus.needle_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:18.859467+00:00
-- url     : https://prove2.me/theorems/3afaa93d-7488-583d-9aae-bc184c716286
-- title:
--   Annulus: needle aux
-- statement:
--   The needle lemma, relative to a reference direction `n₀` almost parallel to all central
--   survivors.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L99-L366
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L99-L366

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}
variable [Fintype ι]
omit [Fintype ι]
set_option maxHeartbeats 4000000

theorem Annulus.needle_aux (P : ι → Plank) {w r : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hsep : AngleSep P w) (hwρ : w ≤ kRho / 1000) (hr : 0 < r) (hrρ : r ≤ kRho / 2000)
    {S A : Finset ι} {n0 : Plane} (hn0 : ‖n0‖ = 1)
    (hpar : ∀ k ∈ S, IsCentral (P k) → |inner ℝ (J n0) (P k).n| < 1 / 5)
    {p0 : Plane} (hp0 : p0 ∈ cell P S A) (hp0r : ‖p0‖ ≤ r)
    (hsub : cell P S A ⊆ closedBall 0 (32 / 1000 * kRho)) :
    ∃ k ∈ S, ∃ l ∈ S, IsCandidate P k l ∧
      ∀ x ∈ cell P S A, |inner ℝ x (P k).n - (P k).mid| ≤
        7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n| := by sorry
