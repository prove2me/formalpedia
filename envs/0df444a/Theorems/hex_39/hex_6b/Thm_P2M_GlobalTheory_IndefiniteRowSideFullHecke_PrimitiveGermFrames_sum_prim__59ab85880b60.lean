-- Prove2me | Theorems.hex_39.hex_6b.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PrimitiveGermFrames_sum_prim__59ab85880b60
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_PrimitiveGermFrames_sum_prim__59ab85880b60
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:59:43.086714+00:00
-- url     : https://prove2.me/theorems/396b8444-0f27-5c4c-9076-497b5913461e
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Primitive Germ Frames sum prim  59ab85880b60: P2 M Global Theory Indefinite Row Side Full Hecke Primitive Germ Frames sum prim  59ab85880b60
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Primitive Germ Frames sum prim  59ab85880b60 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Primitive Germ Frames sum prim  59ab85880b60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/PrimitiveGermFrames.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/PrimitiveGermFrames.lean#L110-L111

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
variable {X₀ : Scheme.{0}} {S : Type} [CommRing S]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_PrimitiveGermFrames_sum_prim__59ab85880b60 : ∑ k, primε k = -1 := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«PrimitiveGermFrames».«sum_primε» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_PrimitiveGermFrames_sum_prim__59ab85880b60
