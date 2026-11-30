-- Prove2me | Theorems.hex_08.hex_e9.Thm_GlobalTheory_CMSpreadCompare_rt0_ne_zero
-- name    : GlobalTheory.CMSpreadCompare.rt0_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:16:52.988214+00:00
-- url     : https://prove2.me/theorems/08e93b43-83f5-5b81-a919-0cf246199904
-- title:
--   CMSpread Compare: rt0 ne zero
-- statement:
--   The CMSpread Compare construction uses the rt0 ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAlgFamilyIff.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAlgFamilyIff.lean#L26-L29

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_5d.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CMUniformizationSpread
import Definitions.hex_7d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyBaseChange
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CMSpreadCompare.rt0_ne_zero (H : Host E) : H.rt0 ≠ 0 := by sorry
