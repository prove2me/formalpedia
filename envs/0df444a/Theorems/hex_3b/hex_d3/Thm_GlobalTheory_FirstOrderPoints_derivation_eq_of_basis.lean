-- Prove2me | Theorems.hex_3b.hex_d3.Thm_GlobalTheory_FirstOrderPoints_derivation_eq_of_basis
-- name    : GlobalTheory.FirstOrderPoints.derivation_eq_of_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:49.144717+00:00
-- url     : https://prove2.me/theorems/3bd3b131-89d1-4156-845c-f006235a6b92
-- title:
--   First Order Points: derivation eq of basis
-- statement:
--   The First Order Points construction uses the derivation eq of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroDeformationFactorsThroughLinear.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroDeformationFactorsThroughLinear.lean#L41-L44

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

theorem GlobalTheory.FirstOrderPoints.derivation_eq_of_basis {ι : Type} (e : Module.Basis ι B Ω[B⁄R₀]) (D D' : Derivation R₀ B K)
    (h : ∀ j, D.liftKaehlerDifferential (e j) = D'.liftKaehlerDifferential (e j)) : D = D' := by sorry
