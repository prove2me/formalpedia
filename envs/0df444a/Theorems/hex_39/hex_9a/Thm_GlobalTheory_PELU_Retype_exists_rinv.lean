-- Prove2me | Theorems.hex_39.hex_9a.Thm_GlobalTheory_PELU_Retype_exists_rinv
-- name    : GlobalTheory.PELU.Retype.exists_rinv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:45:27.535482+00:00
-- url     : https://prove2.me/theorems/399a7b81-7d25-512d-812f-09fcbb63536b
-- title:
--   Retype: exists rinv
-- statement:
--   The Retype construction uses the exists rinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L128-L135

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstantStatement
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemisimpleRingOfPosFormAdjointClosedStatement
import Definitions.hex_a3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriodStatement
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLatticeFamilyRetypePeriodType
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
open GlobalTheory GlobalTheory.PELU GlobalTheory.PELU.Retype
variable {O : Type} [Ring O] {bar : O → O} {g r : ℕ}

theorem GlobalTheory.PELU.Retype.exists_rinv (V : Matrix (Fin g) (Fin r) ℂ) (h : Function.Surjective V.mulVec) :
    ∃ R : Matrix (Fin r) (Fin g) ℂ, V * R = 1 := by sorry
