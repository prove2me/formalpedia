-- Prove2me | Theorems.hex_2b.hex_9a.Thm_GlobalTheory_ArcPts_WeightZero_chr_injective
-- name    : GlobalTheory.ArcPts.WeightZero.chr_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:59:48.104798+00:00
-- url     : https://prove2.me/theorems/2b9a409f-3fb0-40a0-a83e-590f3f209af0
-- title:
--   Weight Zero: chr injective
-- statement:
--   The Weight Zero construction uses the chr injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CoeffMulFSum.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CoeffMulFSum.lean#L18-L47

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_ce.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoeffMulFSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.WeightZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped LaurentSeries
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)

theorem GlobalTheory.ArcPts.WeightZero.chr_injective : Function.Injective (chr A) := by sorry
