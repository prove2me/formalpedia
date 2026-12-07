-- Prove2me | Theorems.hex_26.hex_83.Thm_Kyprianou_Ch10_Lamperti_levy_path_realization
-- name    : Kyprianou.Ch10.Lamperti.levy_path_realization
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T13:27:46.058636+00:00
-- url     : https://prove2.me/theorems/26830196-6f12-58b6-8fb8-df41c9888d62
-- title:
--   The residual: existence of the Levy path realizing the CSBP
-- statement:
--   The residual of the reverse Lamperti construction: the existence of a Levy path on a standard Borel space whose marginals are the law of the CSBP and whose lifetime is the reverse Lamperti of that CSBP, with independent killing and the killed Laplace exponent. Every Proved card in the Chapter 10 or Chapter 8 corpus assumes such a path rather than constructing one, so this is the remaining mathematics of Theorem 10.2 in the reverse direction. The canonical driver step is carried by Kyprianou.Ch10.Lamperti.reverse_coupled_construction_v2. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10; round nineteen third revision of the Corollary 10.8 obligation and second revision of the reverse coupled construction

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10

/-- The residual of the reverse Lamperti construction: the existence of the driver data, a
    Levy path on a standard Borel space with the law of the CSBP, a driver model on that
    space, and the lifetime identity against the reverse Lamperti. -/

theorem Kyprianou.Ch10.Lamperti.levy_path_realization :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (D : Type)
      [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D],
      HasBranching Y → HasPathMarkov Y → Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
      HasIdentifiedMechanism Y T →
      ∃ (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (V : CSBPRaw D),
        Measurable ζ ∧ Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧
        HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
        (∀ x : Time, 0 < x → V.law x = X.law (x : ℝ)) ∧
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag V ∧
        (∀ x : Time, 0 < x →
          (Y.law x).map (fun w (q : ℚ) => Y.process (Real.toNNReal (q : ℝ)) w) =
            (V.law x).map (fun w (q : ℚ) => V.process (Real.toNNReal (q : ℝ)) w)) ∧
        (∀ x : Time, 0 < x → ∀ᵐ d ∂ X.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime X.path
            (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t d =
            lampertiReverse V d t) := by
  sorry
