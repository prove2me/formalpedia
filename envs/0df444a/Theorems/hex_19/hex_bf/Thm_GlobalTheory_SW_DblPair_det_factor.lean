-- Prove2me | Theorems.hex_19.hex_bf.Thm_GlobalTheory_SW_DblPair_det_factor
-- name    : GlobalTheory.SW.DblPair.det_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:46.45096+00:00
-- url     : https://prove2.me/theorems/19bfc53e-f22d-5da1-85a5-d53ed247c185
-- title:
--   Dbl Pair: det factor
-- statement:
--   The Dbl Pair construction uses the det factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L393-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L393-L396

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.DblPair.det_factor {l a q d : ℂ} (hl : l ≠ 0) (ha : a ≠ 0) (hq : q ≠ 0) (hd : d ≠ 0) (m : ℕ) :
    ((l * (q * d) * (a * q)) ^ m)⁻¹ * (q * d) ^ (m + m) = d ^ m * ((l * a) ^ m)⁻¹ := by sorry
