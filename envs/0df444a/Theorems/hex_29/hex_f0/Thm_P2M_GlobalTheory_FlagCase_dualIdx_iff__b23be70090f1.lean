-- Prove2me | Theorems.hex_29.hex_f0.Thm_P2M_GlobalTheory_FlagCase_dualIdx_iff__b23be70090f1
-- name    : P2M_GlobalTheory_FlagCase_dualIdx_iff__b23be70090f1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:55:19.021135+00:00
-- url     : https://prove2.me/theorems/29f0471f-8e4e-4048-ad9b-3138903413df
-- title:
--   P2 M Global Theory Flag Case dual Idx iff  b23be70090f1: P2 M Global Theory Flag Case dual Idx iff  b23be70090f1
-- statement:
--   The P2 M Global Theory Flag Case dual Idx iff  b23be70090f1 construction uses the P2 M Global Theory Flag Case dual Idx iff  b23be70090f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricUnipotentMemOfFlagCongruenceDual.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricUnipotentMemOfFlagCongruenceDual.lean#L10-L12

import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagCongruenceDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagCase

theorem P2M_GlobalTheory_FlagCase_dualIdx_iff__b23be70090f1 {ρ k a b : ℕ} (ha : a < 2 * ρ + k + 1) (hb : b < 2 * ρ + k + 1) :
    a = dualIdx ρ k b ↔ b = dualIdx ρ k a := by sorry

alias «GlobalTheory».«FlagCase».«dualIdx_iff'» := P2M_GlobalTheory_FlagCase_dualIdx_iff__b23be70090f1
