-- Prove2me | Theorems.hex_00.hex_c4.Thm_GlobalTheory_Poinc_DeepLab_epi_spMap_field
-- name    : GlobalTheory.Poinc.DeepLab.epi_spMap_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:46:25.481812+00:00
-- url     : https://prove2.me/theorems/00c408f6-decb-519f-87b4-d1a20ba4ef4e
-- title:
--   Deep Lab: epi sp Map field
-- statement:
--   The Deep Lab construction uses the epi sp Map field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaLabelCommonGenericFibrePullback.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaLabelCommonGenericFibrePullback.lean#L15-L21

import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLabelCommonGenericFibrePullback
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
attribute [local instance] Over.cartesianMonoidalCategory
open MonObj
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.DeepLab

theorem GlobalTheory.Poinc.DeepLab.epi_spMap_field {K L : Type} [Field K] [Field L] (f : K →+* L) : Epi (spMap f) := by sorry
