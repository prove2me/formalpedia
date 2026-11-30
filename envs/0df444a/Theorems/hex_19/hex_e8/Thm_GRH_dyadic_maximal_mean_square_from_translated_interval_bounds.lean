-- Prove2me | Theorems.hex_19.hex_e8.Thm_GRH_dyadic_maximal_mean_square_from_translated_interval_bounds
-- name    : GRH.dyadic_maximal_mean_square_from_translated_interval_bounds
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T15:00:28.952901+00:00
-- url     : https://prove2.me/theorems/19e8a7e4-c1b5-402d-a10f-ce2e79655aaf
-- title:
--   A dyadic maximal mean-square bound with a separate cutoff for every row
-- statement:
--   Suppose the weighted energy of every translated interval of dyadic length L is at most (D²+13L)L. From any common origin, choose a different prefix length at most X=2^J for each row. Their total weighted squared increment is at most ((J+1)D√X+8X)².
-- source:
--   Masullo RH specialization, following the square sampling criterion https://prove2.me/theorems/5cb8dc52-a859-486d-b1ac-6309be44f966 and its open arithmetic input https://prove2.me/theorems/8f1eac04-7aab-4f57-af67-fd81727d6431. The argument is a weighted dyadic maximal estimate based on finite Cauchy–Schwarz.

import Mathlib.Analysis.Real.Sqrt
open Finset

theorem GRH.dyadic_maximal_mean_square_from_translated_interval_bounds {ι : Type*} (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (F : ι → ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (blocks : ∀ h j : ℕ,
      (∑ i ∈ S, w i*(F i (h+2^j)-F i h)^2) ≤ (D^2+13*(2:ℝ)^j)*(2:ℝ)^j) :
    ∀ J h : ℕ, ∀ n : ι → ℕ, (∀ i ∈ S, n i ≤ 2^J) →
      (∑ i ∈ S, w i*(F i (h+n i)-F i h)^2) ≤
        (((J:ℝ)+1)*D*Real.sqrt ((2:ℝ)^J)+8*(2:ℝ)^J)^2 := by sorry
