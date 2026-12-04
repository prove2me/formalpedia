-- Prove2me | Theorems.hex_16.hex_ad.Thm_GlobalTheory_CBGal_Model_slightlyReg_twist
-- name    : GlobalTheory.CBGal.Model.slightlyReg_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:22:00.637133+00:00
-- url     : https://prove2.me/theorems/16add8d3-c60f-5cc8-9c71-55f88414057e
-- title:
--   Model: slightly Reg twist
-- statement:
--   The Model construction uses the slightly Reg twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotSlightlyRegRankOne.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotSlightlyRegRankOne.lean#L52-L55

import Mathlib
import Definitions.hex_eb.hex_18.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OddOrSlightlyRegIffOfEven
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotSlightlyRegRankOne
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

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

theorem GlobalTheory.CBGal.Model.slightlyReg_twist (π : CuspSub E a) (χ : HChar E) : SlightlyReg (π.twist χ) ↔ SlightlyReg π := by sorry
