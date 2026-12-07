-- Prove2me | solution 1 for Kyprianou.Ch10.Lamperti.reverse_coupled_construction_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T13:29:36.470237+00:00
-- url     : https://prove2.me/submissions/66b91b16-8864-4435-9c84-2659ceab80e4

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Theorems.hex_e7.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_reverse_lamperti_from_matching_canonical_driver

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

/-- The canonical driver step of the reverse coupled construction. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (D : Type)
      [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D],
      HasBranching Y → HasPathMarkov Y → Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
      HasIdentifiedMechanism Y T →
      (∃ (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (V : CSBPRaw D),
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
            lampertiReverse V d t))
      →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
        letI : MeasurableSpace Ω' := m'
        ∃ (lift : Ω' → Ω) (Z : Levy.PositiveJumpPaths Ω') (kill : Ω' → Mass),
          Measurable lift ∧ Levy.HasLevyLaw Z ∧ IndependentKilling Z kill ∧
          HasKilledLaplaceExponent Z kill T ∧
          (∀ x : Time, 0 < x → Killing.HasExponentialKilling (Z.law (x : ℝ)) kill T.killing) ∧
          (∀ x : Time, 0 < x → (Z.law (x : ℝ)).map lift = Y.law x) ∧
          (∀ x : Time, 0 < x → ∀ᵐ w ∂ Z.law (x : ℝ), ∀ t : Time,
            Killing.atLifetime Z.path
              (Killing.firstLifetime (Levy.firstStrictNegative Z.path) kill) t w =
              lampertiReverse Y (lift w) t) := by
  intro Ω m Y T D instD instSB instNE hB hM hCad hT hex
  rcases hex with ⟨X, ζ, V, hζ, hX, hI, hE, hK, hVL, hV, hSame, hInv⟩
  exact Kyprianou.Ch10.LampertiRepair.reverse_lamperti_from_matching_canonical_driver
    Y hCad X ζ hζ T hX hI hE hK V hV hVL hSame hInv
