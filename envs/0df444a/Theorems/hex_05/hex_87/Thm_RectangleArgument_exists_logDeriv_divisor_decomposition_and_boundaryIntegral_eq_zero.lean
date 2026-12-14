-- Prove2me | Theorems.hex_05.hex_87.Thm_RectangleArgument_exists_logDeriv_divisor_decomposition_and_boundaryIntegral_eq_zero
-- name    : RectangleArgument.exists_logDeriv_divisor_decomposition_and_boundaryIntegral_eq_zero
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:38:38.53278+00:00
-- url     : https://prove2.me/theorems/0587abca-5c10-55f5-bf2a-11ab79510684
-- title:
--   Finite-divisor decomposition with a zero rectangle integral
-- statement:
--   For meromorphic $f$ with finite meromorphic-order at every point of a compact set $K$ and a rectangle inside the interior of $K$, there is an analytic nonvanishing $g$. Codiscretely on the interior, $\operatorname{logDeriv} f$ decomposes into the finite divisor sum plus $\operatorname{logDeriv} g$, and the rectangle integral of $\operatorname{logDeriv} g$ is zero. This is not yet a full zero-count vanishing result.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: RectangleArgument.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
namespace RectangleArgument
/-- The positively oriented boundary integral over the rectangle with opposite
corners `z` and `w`, in the same normal form as Mathlib's rectangle theorems. -/
def boundaryIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x in z.re..w.re, F (x + z.im * Complex.I)) -
      (∫ x in z.re..w.re, F (x + w.im * Complex.I)) +
    Complex.I • (∫ y in z.im..w.im, F (w.re + y * Complex.I)) -
      Complex.I • (∫ y in z.im..w.im, F (z.re + y * Complex.I))
end RectangleArgument

open RectangleArgument


theorem RectangleArgument.exists_logDeriv_divisor_decomposition_and_boundaryIntegral_eq_zero
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : MeromorphicOn f K) (horder : ∀ u : K, meromorphicOrderAt f u ≠ ⊤)
    {z w : ℂ} (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ interior K) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (interior K) ∧
      (∀ u : interior K, g u ≠ 0) ∧
      logDeriv f =ᶠ[codiscreteWithin (interior K)]
        (fun x ↦ (∑ᶠ u, (MeromorphicOn.divisor f (interior K) u : ℂ) / (x - u)) +
          logDeriv g x) ∧
      boundaryIntegral (logDeriv g) z w = 0 := by sorry
