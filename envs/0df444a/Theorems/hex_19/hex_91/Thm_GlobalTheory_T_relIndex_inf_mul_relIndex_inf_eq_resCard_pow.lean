-- Prove2me | Theorems.hex_19.hex_91.Thm_GlobalTheory_T_relIndex_inf_mul_relIndex_inf_eq_resCard_pow
-- name    : GlobalTheory.T.relIndex_inf_mul_relIndex_inf_eq_resCard_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:34:21.030197+00:00
-- url     : https://prove2.me/theorems/1991ec5f-b5f0-43ba-bbf2-a19950f0f324
-- title:
--   T: rel Index inf mul rel Index inf eq res Card pow
-- statement:
--   The T construction uses the rel Index inf mul rel Index inf eq res Card pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexScaledMaxIdealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexScaledMaxIdealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexScaledMaxIdeal
import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexScaledMaxIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel GlobalTheory.SplitWeil
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_inf_mul_relIndex_inf_eq_resCard_pow : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ (c : ℤ) (L P : AddSubgroup k), (∀ x, x ∈ L ↔ valuation k x < 1) → (∀ x, x ∈ P ↔ valuation k (((ϖ ^ c : kˣ) : k) * x) < 1) → (P ⊓ L).relIndex P * (P ⊓ L).relIndex L = resCard k ^ c.natAbs := by sorry
