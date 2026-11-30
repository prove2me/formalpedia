-- Prove2me | Theorems.hex_46.hex_6c.Thm_GlobalTheory_ParahoricConjBlocks_val_lt_one_iff
-- name    : GlobalTheory.ParahoricConjBlocks.val_lt_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:00.700638+00:00
-- url     : https://prove2.me/theorems/466c6b3f-ab49-4ac9-9c3f-e524ee6c6ebe
-- title:
--   Parahoric Conj Blocks: val lt one iff
-- statement:
--   The Parahoric Conj Blocks construction uses the val lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L11-L13

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ParahoricConjBlocks.val_lt_one_iff {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (z : k) :
    valuation k z < 1 ↔ valuation k z ≤ valuation k (ϖ : k) := by sorry
