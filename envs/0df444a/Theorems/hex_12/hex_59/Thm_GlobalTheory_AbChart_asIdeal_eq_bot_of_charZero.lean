-- Prove2me | Theorems.hex_12.hex_59.Thm_GlobalTheory_AbChart_asIdeal_eq_bot_of_charZero
-- name    : GlobalTheory.AbChart.asIdeal_eq_bot_of_charZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:38.865581+00:00
-- url     : https://prove2.me/theorems/12591b8c-4c82-54df-9869-458c03d329a3
-- title:
--   Ab Chart: as Ideal eq bot of char Zero
-- statement:
--   The Ab Chart construction uses the as Ideal eq bot of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianLocusPointMemRangeSiegelModuliOpenImmersi.lean#L72-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianLocusPointMemRangeSiegelModuliOpenImmersi.lean#L72-L99

import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_51.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianIsAbelianSchemeLocalizationAbelianLocStatement
import Definitions.hex_83.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalSiegelObjectExtensionAbelianLocusStatement
import Definitions.hex_45.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLocusPointMemRangeSiegelModuliOpenImmersi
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbChart

theorem GlobalTheory.AbChart.asIdeal_eq_bot_of_charZero : ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] (x : Sp K ⟶ Sp (cycAway n)) (q : Sp K), (x q).asIdeal = ⊥ := by sorry
