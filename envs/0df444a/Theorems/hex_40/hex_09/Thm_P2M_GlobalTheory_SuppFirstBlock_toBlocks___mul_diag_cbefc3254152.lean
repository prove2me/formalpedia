-- Prove2me | Theorems.hex_40.hex_09.Thm_P2M_GlobalTheory_SuppFirstBlock_toBlocks___mul_diag_cbefc3254152
-- name    : P2M_GlobalTheory_SuppFirstBlock_toBlocks___mul_diag_cbefc3254152
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:39:21.28018+00:00
-- url     : https://prove2.me/theorems/400971b4-e70e-567e-8c70-113666221505
-- title:
--   P2 M Global Theory Supp First Block to Blocks   mul diag cbefc3254152: P2 M Global Theory Supp First Block to Blocks   mul diag cbefc3254152
-- statement:
--   The P2 M Global Theory Supp First Block to Blocks   mul diag cbefc3254152 construction uses the P2 M Global Theory Supp First Block to Blocks   mul diag cbefc3254152 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIntegralGLOfInParahoricDatumSupportMulBlockDi.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIntegralGLOfInParahoricDatumSupportMulBlockDi.lean#L8-L13

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_75.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntegralGLOfInParahoricDatumSupportMulBlockDi
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.SuppFirstBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_SuppFirstBlock_toBlocks___mul_diag_cbefc3254152 {A D E : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (z : Matrix (A ⊕ E) (A ⊕ D) k) (x : GL A k) (y : GL D k) :
    (z * (emb₂ k (Equiv.refl (A ⊕ D)) (x, y) : Matrix (A ⊕ D) (A ⊕ D) k)).toBlocks₁₁ = z.toBlocks₁₁ * x.val := by sorry

alias «GlobalTheory».«SuppFirstBlock».«toBlocks₁₁_mul_diag» := P2M_GlobalTheory_SuppFirstBlock_toBlocks___mul_diag_cbefc3254152
