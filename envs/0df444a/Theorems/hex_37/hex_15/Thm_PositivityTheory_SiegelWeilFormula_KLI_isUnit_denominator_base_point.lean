-- Prove2me | Theorems.hex_37.hex_15.Thm_PositivityTheory_SiegelWeilFormula_KLI_isUnit_denominator_base_point
-- name    : PositivityTheory.SiegelWeilFormula.KLI.isUnit_denominator_base_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:08:11.606045+00:00
-- url     : https://prove2.me/theorems/3715f463-626e-5c2c-a2ed-96ea06a64a09
-- title:
--   KLI: is Unit denominator base point
-- statement:
--   The KLI construction uses the is Unit denominator base point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/IsUnitDenominatorBasePoint.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/IsUnitDenominatorBasePoint.lean#L26-L49

import Definitions.hex_d8.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_UnitDetOfUnitary
import Definitions.hex_77.hex_45.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IsUnitDenominatorBasePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
open Complex

theorem PositivityTheory.SiegelWeilFormula.KLI.isUnit_denominator_base_point (sg : ℤˣ) (g : GR n) : IsUnit ((mR g).toBlocks₂₁ * Z0 sg + (mR g).toBlocks₂₂).det := by sorry
