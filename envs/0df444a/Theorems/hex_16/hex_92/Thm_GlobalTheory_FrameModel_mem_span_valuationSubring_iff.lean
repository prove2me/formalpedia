-- Prove2me | Theorems.hex_16.hex_92.Thm_GlobalTheory_FrameModel_mem_span_valuationSubring_iff
-- name    : GlobalTheory.FrameModel.mem_span_valuationSubring_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:35:47.368399+00:00
-- url     : https://prove2.me/theorems/16921d23-c065-418c-837a-6cb19676afa7
-- title:
--   Frame Model: mem span valuation Subring iff
-- statement:
--   The Frame Model construction uses the mem span valuation Subring iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanValuationSubringIff.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanValuationSubringIff.lean#L24-L51

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]

theorem GlobalTheory.FrameModel.mem_span_valuationSubring_iff (hv : v.Integers O) {W : Type} [AddCommGroup W] [Module C W]
    [Module O W] [IsScalarTower O C W] [Module v.valuationSubring W]
    [IsScalarTower v.valuationSubring C W] (s : Set W) (x : W) :
    x ∈ Submodule.span v.valuationSubring s ↔ x ∈ Submodule.span O s := by sorry
