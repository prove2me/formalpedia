-- Prove2me | Theorems.hex_34.hex_4d.Thm_GlobalTheory_CBGal_Model_not_slightlyReg_rank_one
-- name    : GlobalTheory.CBGal.Model.not_slightlyReg_rank_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:21:32.018662+00:00
-- url     : https://prove2.me/theorems/344dee5c-f0f4-5b27-9065-48be4474c604
-- title:
--   Model: not slightly Reg rank one
-- statement:
--   The Model construction uses the not slightly Reg rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotSlightlyRegRankOne.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotSlightlyRegRankOne.lean#L12-L14

import Mathlib
import Definitions.hex_eb.hex_18.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OddOrSlightlyRegIffOfEven
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotSlightlyRegRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
open GlobalTheory.CBGal
open GlobalTheory GlobalTheory.CBGal GlobalTheory.CBGal.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CBGal.Model.not_slightlyReg_rank_one (π : CuspSub E 1) : ¬ SlightlyReg π := by sorry
