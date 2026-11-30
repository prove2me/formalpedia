-- Prove2me | Theorems.hex_2e.hex_e3.Thm_PvsNP_repeated_projection_capacity
-- name    : PvsNP.repeated_projection_capacity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:42:22.090751+00:00
-- url     : https://prove2.me/theorems/2ee317ac-f6de-531d-9e20-63e4356e3117
-- title:
--   Finite projection capacity with a bounded number of failures per word
-- statement:
--   Consider a finite family of words and projections. Each word passes at least the number of projections minus an error allowance. Every projection passes at most a fixed number of words. The product of the number of words and the per-word lower bound is at most the product of the number of projections and the per-projection upper bound.
-- source:
--   Double counting low-weight repeated words covered by approximate affine pieces.

import Mathlib

theorem PvsNP.repeated_projection_capacity {Word Layer : Type*}
    (words : Finset Word) (layers : Finset Layer) (good : Word → Layer → Prop)
    [DecidableRel good] (error capacity : ℕ)
    (wordHits : ∀ w ∈ words, layers.card - error ≤ (layers.filter (good w)).card)
    (layerCap : ∀ l ∈ layers, (words.filter (fun w => good w l)).card ≤ capacity) :
    words.card * (layers.card - error) ≤ layers.card * capacity := by sorry
