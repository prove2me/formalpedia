-- Prove2me | Theorems.hex_12.hex_28.Thm_Kyprianou_Ch08_StageB_zeroDiscountRightSecantFromVolterraV1
-- name    : Kyprianou.Ch08.StageB.zeroDiscountRightSecantFromVolterraV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:49:08.727359+00:00
-- url     : https://prove2.me/theorems/1228f0d8-ac31-54d6-ab02-bc2ecb95e088
-- title:
--   Zero-discount endpoint slope from the scale Volterra identity
-- statement:
--   If a nonnegative nondecreasing pair of continuous scale profiles obeys the Volterra discount identity and agrees at zero, the extended origin slope for the zero-discount profile follows from that for the positive-discount profile by subtracting the discount times the product of the two origin values.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Exercise 8.5(ii) (supporting lemma).

import Theorems.hex_b7.hex_43.Thm_Kyprianou_Ch08_StageB_causalConvolutionRightSlopeAtOriginV1
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology

/-- Transfer the positive-discount right slope to zero discount via the Volterra identity. -/

theorem Kyprianou.Ch08.StageB.zeroDiscountRightSecantFromVolterraV1 (f g : ℝ → ℝ) (q : ℝ) (L : EReal)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hmf : MonotoneOn f (Ici 0)) (hmg : MonotoneOn g (Ici 0))
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0) (h0 : g 0 = f 0)
    (hvol : ∀ x : ℝ, 0 < x → g x = f x + q * ∫ s in Ioc 0 x, f s * g (x - s))
    (hL : Tendsto (fun x : ℝ => (((g x - g 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun x : ℝ => (((f x - f 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (L + ((-q * (f 0 * g 0) : ℝ) : EReal))) := by sorry
