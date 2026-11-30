-- Prove2me | Theorems.hex_30.hex_ad.Thm_GlobalTheory_TypeDim_Coset_permGL_mem_parab
-- name    : GlobalTheory.TypeDim.Coset.permGL_mem_parab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:23.877312+00:00
-- url     : https://prove2.me/theorems/30ad8769-e808-533c-9f3b-6d52d6622361
-- title:
--   Coset: perm GL mem parab
-- statement:
--   The Coset construction uses the perm GL mem parab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L114-L118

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

theorem GlobalTheory.TypeDim.Coset.permGL_mem_parab (F : Type) [Field F] {r t : ℕ} {v : Equiv.Perm (Fin (r + t))} (hv : Pres r t v) :
    Parabolic.permGL F v ∈ parab F (part r t) := by sorry
