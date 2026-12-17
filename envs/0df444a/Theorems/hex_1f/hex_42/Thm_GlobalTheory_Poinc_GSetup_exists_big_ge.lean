-- Prove2me | Theorems.hex_1f.hex_42.Thm_GlobalTheory_Poinc_GSetup_exists_big_ge
-- name    : GlobalTheory.Poinc.GSetup.exists_big_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:23:37.950527+00:00
-- url     : https://prove2.me/theorems/1f425c89-bcd3-583c-b0bc-70bf3f7b736c
-- title:
--   GSetup: exists big ge
-- statement:
--   The GSetup construction uses the exists big ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8ThetaSetupGenericPointExists.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8ThetaSetupGenericPointExists.lean#L18-L39

import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Mathlib
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_8f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartSiegelLevelCoverSharpThetaStatement
import Definitions.hex_38.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelNormalisationDedekindStatement
import Definitions.hex_16.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ThetaSetupGenericPointExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GSetup
open GlobalTheory.ThetaSysOfObj

theorem GlobalTheory.Poinc.GSetup.exists_big_ge (g n : ℕ) (hn : 2 ≤ n) (B : ℕ) : ∃ k j₁ : ℕ, 2 ≤ k ∧ B ≤ (n ^ k) ^ 2 ∧ 1 ≤ j₁ ∧ ∀ j ≥ j₁,
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω),
      S.g = g → S.N = (n ^ k) ^ 2 → S.r = n ^ j → S.Big := by sorry
