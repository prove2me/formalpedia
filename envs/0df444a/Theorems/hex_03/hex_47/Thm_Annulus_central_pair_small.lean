-- Prove2me | Theorems.hex_03.hex_47.Thm_Annulus_central_pair_small
-- name    : Annulus.central_pair_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:37.560386+00:00
-- url     : https://prove2.me/theorems/0347f9d2-b820-551d-8393-47ce8850e479
-- title:
--   Annulus: central pair small
-- statement:
--   If the final hole is small, any two central survivors are almost parallel.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L76-L103
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L76-L103

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.central_pair_small (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hsep : AngleSep P w) {S : Finset ι} (hfinS : ∀ k ∈ S, ∀ l ∈ S, ¬ IsRemovable P k l)
    (hsmall : volume (holeS P S) < ENNReal.ofReal (kRho ^ 2 / 1000)) :
    ∀ k ∈ S, ∀ l ∈ S, IsCentral (P k) → IsCentral (P l) →
      |inner ℝ (J (P k).n) (P l).n| < 1 / 5 := by sorry
