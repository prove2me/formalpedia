-- Prove2me | Theorems.hex_15.hex_16.Thm_periodicPositiveLowerWindowsAgainstInfiniteMonotoneTailDivergeV1
-- name    : periodicPositiveLowerWindowsAgainstInfiniteMonotoneTailDivergeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:48:41.58917+00:00
-- url     : https://prove2.me/theorems/15165736-2f8b-520b-b125-7c445a03ee85
-- title:
--   Repeated lower windows detect an infinite monotone tail
-- statement:
--   On each equally spaced window the sampled factor stays bounded below; monotonicity compares the intervening tail mass to the previous window. A finite weighted integral would force the entire tail to be integrable.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem periodicPositiveLowerWindowsAgainstInfiniteMonotoneTailDivergeV1
    (T G : ℝ → ENNReal) (hT : Antitone T) (hTop : T 0 ≠ ⊤)
    (hInfinite : (∫⁻ s in Ici (0:ℝ), T s ∂volume) = ⊤)
    (a d b : ℝ) (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) (hb : 0 < b)
    (hWindow : ∀ (n : ℕ) s, s ∈ Ioc ((n:ℝ)*a) ((n:ℝ)*a+d) → ENNReal.ofReal b ≤ G s) :
    (∫⁻ s in Ici (0:ℝ), T s * G s ∂volume) = ⊤ := by sorry
