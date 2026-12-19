-- Prove2me | Theorems.hex_0b.hex_da.Thm_GlobalTheory_GenMap_genMapSt
-- name    : GlobalTheory.GenMap.genMapSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:53:06.250285+00:00
-- url     : https://prove2.me/theorems/0bda3036-2eed-51bd-bce6-5c00097433a9
-- title:
--   Gen Map: gen Map St
-- statement:
--   The Gen Map construction uses the gen Map St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericMapHolds.lean#L50-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericMapHolds.lean#L50-L89

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
import Definitions.hex_85.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueSt
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_2a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointOfFlatLocalStatement
import Definitions.hex_e6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOfRefinedFanStatement
import Definitions.hex_a8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericMapHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenMap

theorem GlobalTheory.GenMap.genMapSt : GenMapSt := by sorry
