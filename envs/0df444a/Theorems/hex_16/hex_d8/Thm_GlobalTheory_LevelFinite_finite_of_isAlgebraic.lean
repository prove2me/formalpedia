-- Prove2me | Theorems.hex_16.hex_d8.Thm_GlobalTheory_LevelFinite_finite_of_isAlgebraic
-- name    : GlobalTheory.LevelFinite.finite_of_isAlgebraic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:53:42.162548+00:00
-- url     : https://prove2.me/theorems/16d87636-12c9-5550-8a37-6817f4eb0d62
-- title:
--   Level Finite: finite of is Algebraic
-- statement:
--   The Level Finite construction uses the finite of is Algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFractionFieldOfFinitelyManyProportionalIma.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFractionFieldOfFinitelyManyProportionalIma.lean#L10-L29

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomAlgebraicClosureApplyEqPowStatement
import Definitions.hex_22.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetOfRingHomCompEqOfFiniteStatement
import Definitions.hex_8a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFieldEmbeddingStalkOfFiniteStalkMapStatement
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFractionFieldOfFinitelyManyProportionalIma
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.LevelFinite.finite_of_isAlgebraic : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) (K0 : Subfield Ω), R.FG → (∀ z : Ω, ∃ a ∈ R, ∃ c ∈ R, z = a / c) → (∀ a : o, algebraMap o Ω a ∈ K0) → Algebra.IsAlgebraic K0 Ω → Module.Finite K0 Ω := by sorry
