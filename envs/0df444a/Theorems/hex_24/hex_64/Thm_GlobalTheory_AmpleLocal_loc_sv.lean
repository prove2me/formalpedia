-- Prove2me | Theorems.hex_24.hex_64.Thm_GlobalTheory_AmpleLocal_loc_sv
-- name    : GlobalTheory.AmpleLocal.loc_sv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:21:48.079615+00:00
-- url     : https://prove2.me/theorems/24640040-ed4c-47bf-8f8c-dcade1122515
-- title:
--   Ample Local: loc sv
-- statement:
--   The Ample Local construction uses the loc sv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RelAmpleOfLocallyOnBase.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RelAmpleOfLocallyOnBase.lean#L278-L280

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}
variable {γ : Y → P.ι} (hγ : ∀ y, y ∈ P.U (γ y))
include hγ

theorem GlobalTheory.AmpleLocal.loc_sv (s : LB.Sec P) : IsLoc (nonzeroLocus s) ⊤ (sv γ s) := by sorry
