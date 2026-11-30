-- Prove2me | Theorems.hex_2f.hex_bd.Thm_GlobalTheory_FlatBaseChangeIdeal_ker_comap_flat
-- name    : GlobalTheory.FlatBaseChangeIdeal.ker_comap_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T13:31:06.29319+00:00
-- url     : https://prove2.me/theorems/2fbd401a-c733-49b7-86cd-c50c5ab979f3
-- title:
--   Flat Base Change Ideal: ker comap flat
-- statement:
--   The Flat Base Change Ideal construction uses the ker comap flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapComapFlat.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapComapFlat.lean#L22-L40

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_98.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComapFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.FormalAlg
open GlobalTheory GlobalTheory.FlatBaseChangeIdeal

theorem GlobalTheory.FlatBaseChangeIdeal.ker_comap_flat {X Y V : Scheme.{0}} (h : X ⟶ Y) [QuasiCompact h] (g : V ⟶ Y) [Flat g] :
    h.ker.comap g = (pullback.fst g h).ker := by sorry
