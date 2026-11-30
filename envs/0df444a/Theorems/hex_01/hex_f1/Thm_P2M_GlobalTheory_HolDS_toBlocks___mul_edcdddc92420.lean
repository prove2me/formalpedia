-- Prove2me | Theorems.hex_01.hex_f1.Thm_P2M_GlobalTheory_HolDS_toBlocks___mul_edcdddc92420
-- name    : P2M_GlobalTheory_HolDS_toBlocks___mul_edcdddc92420
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:41.068847+00:00
-- url     : https://prove2.me/theorems/01f1d702-394f-5878-9ea8-69c50527648c
-- title:
--   P2 M Global Theory Hol DS to Blocks   mul edcdddc92420: P2 M Global Theory Hol DS to Blocks   mul edcdddc92420
-- statement:
--   The P2 M Global Theory Hol DS to Blocks   mul edcdddc92420 construction uses the P2 M Global Theory Hol DS to Blocks   mul edcdddc92420 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L104-L107

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolDS
variable {p q : ℕ}

theorem P2M_GlobalTheory_HolDS_toBlocks___mul_edcdddc92420 (g x : Mat p q) :
    (g * x).toBlocks₂₂ = g.toBlocks₂₁ * x.toBlocks₁₂ + g.toBlocks₂₂ * x.toBlocks₂₂ := by sorry

alias «GlobalTheory».«HolDS».«toBlocks₂₂_mul» := P2M_GlobalTheory_HolDS_toBlocks___mul_edcdddc92420
