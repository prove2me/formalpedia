-- Prove2me | Theorems.hex_45.hex_34.Thm_GlobalTheory_TypeDim_Coset_exists_unit
-- name    : GlobalTheory.TypeDim.Coset.exists_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:44:01.038408+00:00
-- url     : https://prove2.me/theorems/45340c03-fd8c-5a0a-9202-f15dad4f8518
-- title:
--   Coset: exists unit
-- statement:
--   The Coset construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L122-L129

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

theorem GlobalTheory.TypeDim.Coset.exists_unit {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝒪[k]) (B : GL (Fin n) 𝓀[k])
    (h : ∀ i j, IsLocalRing.residue 𝒪[k] (M i j) = B.val i j) : ∃ u : GL (Fin n) 𝒪[k], u.val = M := by sorry
