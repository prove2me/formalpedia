-- Prove2me | Theorems.hex_21.hex_20.Thm_MindUploadOpen_OrientedCovectors_linear_links_collapsible
-- name    : MindUploadOpen.OrientedCovectors.linear_links_collapsible
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:55:49.272016+00:00
-- url     : https://prove2.me/theorems/21201c30-775b-5550-a954-4a0ebebef98a
-- title:
--   Known result: links of missing faces of a linearly realized activity code are collapsible
-- statement:
--   For any finite family of real linear forms, the code built from the positive components of the sign vectors at all inputs has collapsible links of all missing faces. Input dimension 0 and zero linear forms are allowed.
-- source:
--   Alexander Kunin, Caitlin Lienkaemper, and Zvi Rosen, Oriented Matroids and Combinatorial Neural Codes, arXiv:2002.03542v2 (10 November 2022), https://arxiv.org/html/2002.03542v2 ; Combinatorial Theory 3(1) (2023), #14, https://doi.org/10.5070/C63160427 . Section 6.3 immediately before Question 6.7, citing Chen–Frick–Shiu (2019), Theorem 5.10, together with Observation 2.5. Zero forms are harmless empty convex receptive fields. The conclusion uses the shared free-face-collapse definition and does not assume acyclicity.

import Definitions.hex_fa.hex_26.Def_MOP_OrientedCovectors

open MindUploadOpen.ConvexCodes
open MindUploadOpen.LocalMinor
open MindUploadOpen.ShellableBalls
open MindUploadOpen.OrientedCovectors

theorem MindUploadOpen.OrientedCovectors.linear_links_collapsible
    (n d : ℕ) (A : Fin n → ((Fin d → ℝ) →ₗ[ℝ] ℝ)) :
    LocallyGreat (positiveCode (linearCovectors A)) := by
  sorry
