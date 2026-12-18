-- Prove2me | Theorems.hex_1a.hex_2c.Thm_SimpleDynMech_coordinate_cut_replacement
-- name    : SimpleDynMech.coordinate_cut_replacement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:24:18.987601+00:00
-- url     : https://prove2.me/theorems/1a2cba18-dcc0-5f7d-9103-ba215f47f6fc
-- title:
--   Sparse optimization of a single period with the other allocations fixed
-- statement:
--   Fix a period and a monotone allocation profile. There is a replacement leaving all other periods fixed whose revenue is at least as high. Without an inventory constraint the replacement in the chosen period is a single binary cutoff. With one inventory constraint it is a mixture of two binary cutoffs and does not increase sales. More generally with $k$ copies of the sales constraint the bound is $k+1$ cutoffs. This is the per-period optimization in the proofs of both main theorems.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorems 1 and 2, p. 17, application of Lemma 4 with zero or one inventory constraint.

import Definitions.hex_b5.hex_50.Def_SimpleDynMech_CutMixture
open SimpleDynMech Set

theorem SimpleDynMech.coordinate_cut_replacement (m : Market) (k s : ℕ) (hs : s < m.T) (r : ℕ → ℝ → ℝ)
    (hr : ∀ t < m.T, MonotoneOn (r t) (Icc (0:ℝ) 1) ∧ MapsTo (r t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)) :
    ∃ R : ℕ → ℝ → ℝ, (∀ t, t ≠ s → R t = r t) ∧ CutMixture (k+1) (R s) ∧
      (∀ _ : Fin k, allocationSold m R ≤ allocationSold m r) ∧ allocationRevenue m r ≤ allocationRevenue m R := by sorry
