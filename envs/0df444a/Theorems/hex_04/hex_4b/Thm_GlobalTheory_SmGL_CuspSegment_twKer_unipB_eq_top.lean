-- Prove2me | Theorems.hex_04.hex_4b.Thm_GlobalTheory_SmGL_CuspSegment_twKer_unipB_eq_top
-- name    : GlobalTheory.SmGL.CuspSegment.twKer_unipB_eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:23:19.683541+00:00
-- url     : https://prove2.me/theorems/044b00e1-fe8f-542e-88f8-1fa1cb5d5ea4
-- title:
--   Cusp Segment: tw Ker unip B eq top
-- statement:
--   The Cusp Segment construction uses the tw Ker unip B eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubsingletonBorelJacquetOfCuspidalSegmentJacquet.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubsingletonBorelJacquetOfCuspidalSegmentJacquet.lean#L59-L77

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonBorelJacquetOfCuspidalSegmentJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.CuspSegment
variable {R : Type} [CommRing R]

theorem GlobalTheory.SmGL.CuspSegment.twKer_unipB_eq_top {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {d : ℕ} (hd : 1 < d) {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (GL (Fin d) k) W} (hσ : IsCuspidal σ) :
    twKer σ (unipB k (Fin d)) 1 = ⊤ := by sorry
