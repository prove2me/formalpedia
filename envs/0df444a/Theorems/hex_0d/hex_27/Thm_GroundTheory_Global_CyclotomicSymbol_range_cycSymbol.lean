-- Prove2me | Theorems.hex_0d.hex_27.Thm_GroundTheory_Global_CyclotomicSymbol_range_cycSymbol
-- name    : GroundTheory.Global.CyclotomicSymbol.range_cycSymbol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:12:45.457574+00:00
-- url     : https://prove2.me/theorems/0d271a68-98b5-59fb-8f1d-3327c3ac1e38
-- title:
--   Cyclotomic Symbol: range cyc Symbol
-- statement:
--   The Cyclotomic Symbol construction uses the range cyc Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L242-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L242-L250

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)

theorem GroundTheory.Global.CyclotomicSymbol.range_cycSymbol : (cycSymbol K).range = K.1.fixingSubgroup.map cycRestrict := by sorry
