-- Prove2me | Theorems.hex_18.hex_2a.Thm_GRH_subexponential_centered_moebius_square_order_bounds_on_disjoint_windows
-- name    : GRH.subexponential_centered_moebius_square_order_bounds_on_disjoint_windows
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-27T12:23:46.826654+00:00
-- url     : https://prove2.me/theorems/182ade7f-9d00-419e-9f4f-f1ed555fe0e3
-- title:
--   Subexponential growth in disjoint square-order windows for centered Möbius progressions
-- statement:
--   Fix a modulus q and a reduced residue a. For N in the unique window j^2≤log(N+1)/2<(j+1)^2, test only the j^2 Taylor term of the exponential. Bound its product with |B(q,a,N)|/(N+1) by C_m exp(j^2/(m+1)) for each natural m, uniformly over the windows.
-- source:
--   Masullo Riemann hypothesis specialization. Work on the assigned centered Möbius progression bilinear power bound, https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . The remaining analytic growth question for the exact centered Möbius theorem. The preceding open condition used upper cutoff exp((j^2+1)^3), https://prove2.me/theorems/ef3131b5-c5cb-42f0-a8c5-89ef50c32383 .

import Definitions.hex_99.hex_35.Def_GRH_MoebiusBilinear

theorem GRH.subexponential_centered_moebius_square_order_bounds_on_disjoint_windows :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ m : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j N : ℕ,
      (j:ℝ)^2 ≤ Real.log ((N:ℝ)+1)/2 → Real.log ((N:ℝ)+1)/2 < ((j:ℝ)+1)^2 →
      |GRH.centeredMoebiusBilinear q a N|/((N:ℝ)+1) *
        ((Real.log ((N:ℝ)+1)/2)^(j^2)/((j^2).factorial:ℝ)) ≤
        C*Real.exp ((j:ℝ)^2/((m:ℝ)+1)) := by sorry
