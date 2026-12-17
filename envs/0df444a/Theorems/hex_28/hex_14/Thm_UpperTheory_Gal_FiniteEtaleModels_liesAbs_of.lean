-- Prove2me | Theorems.hex_28.hex_14.Thm_UpperTheory_Gal_FiniteEtaleModels_liesAbs_of
-- name    : UpperTheory.Gal.FiniteEtaleModels.liesAbs_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:02.369859+00:00
-- url     : https://prove2.me/theorems/28143bd9-6b6c-5726-a909-0ffdba7ff379
-- title:
--   Finite Etale Models: lies Abs of
-- statement:
--   The Finite Etale Models construction uses the lies Abs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/LiesAbsOf.lean#L22-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/LiesAbsOf.lean#L22-L123

import Mathlib
import Definitions.hex_a6.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LSigFin
import Definitions.hex_db.hex_19.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiesAbsOf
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.G3 (sp)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.FiniteEtaleModels
set_option maxHeartbeats 200000

theorem UpperTheory.Gal.FiniteEtaleModels.liesAbs_of (hP : LPts) (hC : LCount) (hI : LIdx) (hS : SigmaFEt) : LiesAbs := by sorry
