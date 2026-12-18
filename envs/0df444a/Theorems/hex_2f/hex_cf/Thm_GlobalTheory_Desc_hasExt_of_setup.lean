-- Prove2me | Theorems.hex_2f.hex_cf.Thm_GlobalTheory_Desc_hasExt_of_setup
-- name    : GlobalTheory.Desc.hasExt_of_setup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:09:48.302439+00:00
-- url     : https://prove2.me/theorems/2fcfe2f3-7788-599b-8152-609dc946caae
-- title:
--   Desc: has Ext of setup
-- statement:
--   The Desc construction uses the has Ext of setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasExtOfSetup.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasExtOfSetup.lean#L20-L20

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_76.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDescentSeparatedEmbeddingStatement
import Definitions.hex_ad.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsToSemiAbelianOfLocalGroupsStatement
import Definitions.hex_b9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGroupRangeUnionClosedFibresStatement
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasExtOfSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc

theorem GlobalTheory.Desc.hasExt_of_setup : ∀ σ : Setup, HasExt (awayMap σ.f) σ.A := by sorry
