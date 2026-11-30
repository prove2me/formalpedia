-- Prove2me | solution 2 for GDGen3.optimal_history_identity
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-12T11:54:10.922162+00:00
-- url     : https://prove2.me/submissions/0e317dd6-6805-4774-a232-2e554b2f8296

import Mathlib
import Definitions.hex_f0.hex_d5.Def_GDGen3Base
import Definitions.hex_e6.hex_22.Def_GDGen3RootBase
import Theorems.hex_4f.hex_75.Thm_GDGen3_internal_reduction
import Theorems.hex_59.hex_a8.Thm_GDGen3_rootXi_zero
import Theorems.hex_67.hex_81.Thm_GDGen3_rootXi_pos
import Theorems.hex_12.hex_10.Thm_GDGen3_rootXi_quad
import Theorems.hex_26.hex_ea.Thm_GDGen3_rootXi_quad7
import Theorems.hex_fc.hex_9a.Thm_GDGen3_rootXi_pin
import Theorems.hex_20.hex_38.Thm_GDGen3_M_boundary
import Theorems.hex_3c.hex_d2.Thm_GDGen3_inverse_power_boundary

noncomputable section

open Finset

open GDGen3

theorem solution (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (N : ℕ) (hN : 1 ≤ N)
    (hboundary : 1 / r ^ N = 1 + (N : ℝ) * (1 + r))
    (f : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (hP : ∀ i j, P i j = P j i) :
    (1 + r) * smallK N (1 + r) f (fun i => P i i) =
      2 * (∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
        if i = j then 0 else ell r (rootXi r N) N i j * Qv (1 + r) f P i j) := by
  have h := internal_reduction r N hN (rootXi r N) hr hr1
    (fun i hi => rootXi_pos r hr hr1 N i hi) (rootXi_zero r N)
    (fun i hi => rootXi_quad r hr hr1 N i hi)
    (fun i hi => rootXi_quad7 r hr hr1 N i hi) (rootXi_pin r hr hr1 N hN) f P hP
  rw [h, M_boundary r hr hr1 N hN hboundary, inverse_power_boundary r hr N hboundary]
  unfold smallK
  ring
