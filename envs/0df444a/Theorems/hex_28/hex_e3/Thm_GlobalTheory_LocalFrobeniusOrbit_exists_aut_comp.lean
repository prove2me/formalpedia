-- Prove2me | Theorems.hex_28.hex_e3.Thm_GlobalTheory_LocalFrobeniusOrbit_exists_aut_comp
-- name    : GlobalTheory.LocalFrobeniusOrbit.exists_aut_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:34:58.558255+00:00
-- url     : https://prove2.me/theorems/28e355bf-1ade-5cfc-970c-b4f3c9d936bc
-- title:
--   Local Frobenius Orbit: exists aut comp
-- statement:
--   The Local Frobenius Orbit construction uses the exists aut comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompletionEmbeddingsSingleFrobeniusOrbit.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompletionEmbeddingsSingleFrobeniusOrbit.lean#L20-L32

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicAlgClFiniteDenseEqAdjoinStatement
import Definitions.hex_cc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbeddingStatement
import Definitions.hex_38.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroupStatement
import Definitions.hex_a3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletionEmbeddingsSingleFrobeniusOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocalFrobeniusOrbit

theorem GlobalTheory.LocalFrobeniusOrbit.exists_aut_comp {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {l : ℕ} [Fact l.Prime]
    (c ρ : E →+* PadicAlgCl l) : ∃ g : E ≃ₐ[ℚ] E, ∀ x, ρ x = c (g x) := by sorry
