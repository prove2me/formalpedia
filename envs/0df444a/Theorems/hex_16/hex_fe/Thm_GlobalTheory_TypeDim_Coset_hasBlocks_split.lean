-- Prove2me | Theorems.hex_16.hex_fe.Thm_GlobalTheory_TypeDim_Coset_hasBlocks_split
-- name    : GlobalTheory.TypeDim.Coset.hasBlocks_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:24.19648+00:00
-- url     : https://prove2.me/theorems/16fe59a5-10c0-56f6-99f3-284f81f84ff6
-- title:
--   Coset: has Blocks split
-- statement:
--   The Coset construction uses the has Blocks split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L187-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L187-L201

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
import Definitions.hex_28.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.Coset
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TypeDim.Coset.hasBlocks_split {r t : ℕ} {y : GL (Fin (r + t)) 𝒪[k]} {a : GL (Fin r) 𝒪[k]} {d : GL (Fin t) 𝒪[k]}
    (h : HasBlocks y a d) : HasBlocks (diagO a⁻¹ 1 * y) 1 d := by sorry
