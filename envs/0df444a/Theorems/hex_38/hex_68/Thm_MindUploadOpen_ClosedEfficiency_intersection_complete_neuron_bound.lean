-- Prove2me | Theorems.hex_38.hex_68.Thm_MindUploadOpen_ClosedEfficiency_intersection_complete_neuron_bound
-- name    : MindUploadOpen.ClosedEfficiency.intersection_complete_neuron_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:27.396172+00:00
-- url     : https://prove2.me/theorems/3868336e-3a1f-5284-864f-5b58f05f9d30
-- title:
--   交わり完備コードに対する既知の閉次元上界
-- statement:
--   nが2以上で空語を含む交わり完備コードには、最小閉凸実現次元dが存在し、dはn−1以下です。
-- source:
--   R. Amzi Jeffs, Embedding Dimension Phenomena in Intersection Complete Codes, arXiv:1909.13406v2, Theorem 1.9, https://arxiv.org/pdf/1909.13406v2 . The neuron-count upper-bound consequence of the theorem.

import Definitions.hex_ec.hex_8c.Def_MOP_ClosedEfficiency

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions
open MindUploadOpen.ClosedEfficiency

theorem MindUploadOpen.ClosedEfficiency.intersection_complete_neuron_bound
    (n : ℕ) (hn : 2 ≤ n) (C : Code n) (hEmpty : ∅ ∈ C)
    (hComplete : IntersectionComplete C) :
    ∃ d : ℕ, d ≤ n - 1 ∧ ClosedDimExactly n d C := by sorry
