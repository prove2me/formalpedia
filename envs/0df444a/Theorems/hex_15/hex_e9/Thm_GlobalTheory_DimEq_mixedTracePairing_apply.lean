-- Prove2me | Theorems.hex_15.hex_e9.Thm_GlobalTheory_DimEq_mixedTracePairing_apply
-- name    : GlobalTheory.DimEq.mixedTracePairing_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:59:19.345369+00:00
-- url     : https://prove2.me/theorems/15e9b67a-c0df-5882-a6b8-d9ed3214ae58
-- title:
--   Dim Eq: mixed Trace Pairing apply
-- statement:
--   The Dim Eq construction uses the mixed Trace Pairing apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBaseDimEqPeriodSpaceDim.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBaseDimEqPeriodSpaceDim.lean#L24-L25

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_66.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCharts
import Definitions.hex_18.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationsSamePointDifferByIsometryStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCoverStatement
import Definitions.hex_b5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplexStatement
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapLiftsLocallyToPeriodFamiliesStatement
import Definitions.hex_db.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBaseDimEqPeriodSpaceDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.DimEq
variable {O : Type} [Ring O] {bar : O → O} {g : ℕ}

theorem GlobalTheory.DimEq.mixedTracePairing_apply {D D'' : PLat O bar} (M : Matrix (Fin g) (Fin g) ℂ) (P : D''.La →+ (Fin g → ℂ)) (w : D.La ≃ₗ[O] D''.La)
    (x : D.La) : trP M P w x = M *ᵥ P (w x) := by sorry
