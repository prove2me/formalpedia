-- Prove2me | Theorems.hex_17.hex_e9.Thm_NullConeFocusing_sharp_affine_length_bound
-- name    : NullConeFocusing.sharp_affine_length_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:07:34.964823+00:00
-- url     : https://prove2.me/theorems/17e92a46-d6aa-4206-89ea-fde0e3b7d00d
-- title:
--   Sharp conformal length bound for an admissible classical null-cone profile
-- statement:
--   For a classical reduced focusing profile with the specified endpoint, area integral and differential energy bound, the conformal length is at most the explicit logarithmic extremal value minus the endpoint correction. The extremal parameters obey two normalization equations. The correction is strictly positive for a profile with positive initial value.
-- source:
--   Michaël Perreault, Affine length bounds the conformal excursion on a null cone, Theorem 1, version 1.1.2. The Lean declaration is the sharp core_strong bound, including the endpoint correction and parameter equations. Parameter existence and the choice of quantum ordering are separate questions. MIT-licensed upstream Lean code. https://doi.org/10.5281/zenodo.24598332

import Mathlib

open MeasureTheory intervalIntegral Set

theorem NullConeFocusing.sharp_affine_length_bound
    (L P M Lam : ℝ) (hL : 0 < L) (hM : 0 < M) (hP : L < P)
    (hstar1 : L / ((P - L) * (M + L)) = 1)
    (hstar2 : ∫ l in (0:ℝ)..L, l / ((P - l) * (M + l)) = Lam)
    (G G' : ℝ → ℝ)
    (hGc : ContinuousOn G (Icc 0 L))
    (hGd : ∀ x ∈ Ioo 0 L, HasDerivAt G (G' x) x)
    (hG'c : ContinuousOn G' (Icc 0 L))
    (h1 : G L = 1) (h2 : ∫ l in (0:ℝ)..L, G l = Lam)
    (h3 : ∀ l ∈ Icc 0 L, G l ^ 2 ≤ G' l) :
    ∫ l in (0:ℝ)..L, 2 * Real.sqrt (G' l - G l ^ 2)
      ≤ (2 * Real.sqrt (P * M) / (P + M)) * Real.log ((1 + L / M) / (1 - L / P))
        - Real.sqrt (P * M) * G 0 := by sorry
