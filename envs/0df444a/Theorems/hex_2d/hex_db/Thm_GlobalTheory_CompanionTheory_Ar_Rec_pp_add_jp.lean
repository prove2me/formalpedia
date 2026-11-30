-- Prove2me | Theorems.hex_2d.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Rec_pp_add_jp
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.pp_add_jp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:18:40.8936+00:00
-- url     : https://prove2.me/theorems/2ddb25a0-d8ef-5164-a5dd-2c4e6efc9150
-- title:
--   Rec: pp add jp
-- statement:
--   The Rec construction uses the pp add jp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SlCTendsto.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SlCTendsto.lean#L22-L25

import Mathlib
import Definitions.hex_34.hex_66.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EvLApply
import Definitions.hex_81.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlCTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open Formalism.BasicNotions Formalism.MainNotions
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (conjEmb)
variable (D : D7) (i : Fin D.R.m)

theorem GlobalTheory.CompanionTheory.Ar.Rec.pp_add_jp : pp D i + jp D i = D.R.r := by sorry
