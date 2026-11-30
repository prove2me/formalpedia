-- Prove2me | Theorems.hex_42.hex_d6.Thm_GlobalTheory_SW_DiagSplit_ccT_smul
-- name    : GlobalTheory.SW.DiagSplit.ccT_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:33.544824+00:00
-- url     : https://prove2.me/theorems/42d6af4b-1ed9-576b-beaa-b720ccaf7a30
-- title:
--   Diag Split: cc T smul
-- statement:
--   The Diag Split construction uses the cc T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L131-L133

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]

theorem GlobalTheory.SW.DiagSplit.ccT_smul (c : E) (A : Matrix (Fin r) (Fin r) E) : ccT (c • A) = cc c • ccT A := by sorry
