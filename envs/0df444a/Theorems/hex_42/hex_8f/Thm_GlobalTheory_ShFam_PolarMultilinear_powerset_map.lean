-- Prove2me | Theorems.hex_42.hex_8f.Thm_GlobalTheory_ShFam_PolarMultilinear_powerset_map
-- name    : GlobalTheory.ShFam.PolarMultilinear.powerset_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:05:47.996623+00:00
-- url     : https://prove2.me/theorems/428f3ef7-86e6-564e-acad-1aa845097e6e
-- title:
--   Polar Multilinear: powerset map
-- statement:
--   The Polar Multilinear construction uses the powerset map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AltSumMultilinear.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AltSumMultilinear.lean#L10-L14

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AltSumMultilinear
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PolarMultilinear

theorem GlobalTheory.ShFam.PolarMultilinear.powerset_map {α β : Type} (f : α → β) (s : Multiset α) :
    (s.map f).powerset = s.powerset.map (Multiset.map f) := by sorry
