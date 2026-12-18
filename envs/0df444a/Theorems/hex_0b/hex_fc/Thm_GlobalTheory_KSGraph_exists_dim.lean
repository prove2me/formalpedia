-- Prove2me | Theorems.hex_0b.hex_fc.Thm_GlobalTheory_KSGraph_exists_dim
-- name    : GlobalTheory.KSGraph.exists_dim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:15:03.928228+00:00
-- url     : https://prove2.me/theorems/0bfc84da-8aea-512d-9bc9-3a2f0a01a577
-- title:
--   KSGraph: exists dim
-- statement:
--   The KSGraph construction uses the exists dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftDeterminesModFil.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftDeterminesModFil.lean#L23-L29

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_f9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeField
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_d1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationLiftDeterminesModFil
import Theorems.hex_a0.hex_45.Thm_GlobalTheory_HeckePoint_exists_dim
import Theorems.hex_bb.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSGraph

theorem GlobalTheory.KSGraph.exists_dim {k : Type} [Field k] (A' : Over (Sp (DualNumber k))) [GrpObj A']
    (hA' : IsAbelianScheme A') : ∃ g, SmoothOfRelativeDimension g A'.hom := by sorry
