-- Prove2me | Theorems.hex_3e.hex_a1.Thm_GlobalTheory_Izumi_essFiniteType_int_O
-- name    : GlobalTheory.Izumi.essFiniteType_int_O
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:28:58.943985+00:00
-- url     : https://prove2.me/theorems/3ea196b2-4187-51b1-a690-e1ffa520389d
-- title:
--   Izumi: ess Finite Type int O
-- statement:
--   The Izumi construction uses the ess Finite Type int O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingEssFiniteTypeInt.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingEssFiniteTypeInt.lean#L8-L28

import Mathlib
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_c6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingEssFiniteTypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Izumi

theorem GlobalTheory.Izumi.essFiniteType_int_O : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M : RatModel o Ω)
    (x : M.Z), Algebra.EssFiniteType ℤ (M.O x) := by sorry
