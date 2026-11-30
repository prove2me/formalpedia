-- Prove2me | Theorems.hex_30.hex_9b.Thm_GlobalTheory_FirstOrderPoints_liftKaehler_eq_sum
-- name    : GlobalTheory.FirstOrderPoints.liftKaehler_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:50.916985+00:00
-- url     : https://prove2.me/theorems/309bcf04-6a63-4c17-9689-d8e7bd6a335d
-- title:
--   First Order Points: lift Kaehler eq sum
-- statement:
--   The First Order Points construction uses the lift Kaehler eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroDeformationFactorsThroughLinear.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroDeformationFactorsThroughLinear.lean#L46-L59

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FirstOrderPoints
open TrivSqZeroExt
variable {R₀ B K : Type} [CommRing R₀] [CommRing B] [Field K] [Algebra R₀ B]
  [Algebra B K] [Algebra R₀ K] [IsScalarTower R₀ B K]

theorem GlobalTheory.FirstOrderPoints.liftKaehler_eq_sum {ι : Type} [Fintype ι] (D : Derivation R₀ B K) (Ds : ι → Derivation R₀ B K)
    (c : ι → K) (h : ∀ x, D x = ∑ i, c i * Ds i x) (ω : Ω[B⁄R₀]) :
    D.liftKaehlerDifferential ω = ∑ i, c i * (Ds i).liftKaehlerDifferential ω := by sorry
