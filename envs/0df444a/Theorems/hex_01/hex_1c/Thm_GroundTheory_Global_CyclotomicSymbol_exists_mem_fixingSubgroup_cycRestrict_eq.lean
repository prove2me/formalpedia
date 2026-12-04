-- Prove2me | Theorems.hex_01.hex_1c.Thm_GroundTheory_Global_CyclotomicSymbol_exists_mem_fixingSubgroup_cycRestrict_eq
-- name    : GroundTheory.Global.CyclotomicSymbol.exists_mem_fixingSubgroup_cycRestrict_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:10:45.025279+00:00
-- url     : https://prove2.me/theorems/011ca25a-2f79-5b19-bfe9-121506d932cd
-- title:
--   Cyclotomic Symbol: exists mem fixing Subgroup cyc Restrict eq
-- statement:
--   The Cyclotomic Symbol construction uses the exists mem fixing Subgroup cyc Restrict eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L179-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L179-L203

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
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

theorem GroundTheory.Global.CyclotomicSymbol.exists_mem_fixingSubgroup_cycRestrict_eq (c : IdeleClassGroup K.1) :
    ∃ g ∈ K.1.fixingSubgroup, cycRestrict g = cycSymbol K c := by sorry
