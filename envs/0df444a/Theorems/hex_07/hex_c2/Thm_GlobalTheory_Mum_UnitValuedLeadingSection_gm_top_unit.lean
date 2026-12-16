-- Prove2me | Theorems.hex_07.hex_c2.Thm_GlobalTheory_Mum_UnitValuedLeadingSection_gm_top_unit
-- name    : GlobalTheory.Mum.UnitValuedLeadingSection.gm_top_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:39:07.143202+00:00
-- url     : https://prove2.me/theorems/07c2b4a0-7441-59a4-a52e-9e25428c2d2f
-- title:
--   Unit Valued Leading Section: gm top unit
-- statement:
--   The Unit Valued Leading Section construction uses the gm top unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValSectionUnit.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValSectionUnit.lean#L27-L42

import Mathlib
import Definitions.hex_a6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnifAfterFin
import Definitions.hex_9d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8invTranspose
import Definitions.hex_47.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSectionUnit
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UnitValuedLeadingSection
variable (R : Type) [CommRing R] [IsDomain R]
variable {R}

theorem GlobalTheory.Mum.UnitValuedLeadingSection.gm_top_unit {R : Type} [CommRing R] [IsDomain R] (V : (Spec (CommRingCat.of R)).Opens) (hV : V = ⊤)
    (v : Γ(Spec (CommRingCat.of R), V)ˣ) (z : (TK R).left) : ∃ u : Rˣ, gm (jK R) z V v = uK R z u := by sorry
