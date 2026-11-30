-- Prove2me | Theorems.hex_1c.hex_c8.Thm_GlobalTheory_ParahoricVec_leftChar_eq_lam
-- name    : GlobalTheory.ParahoricVec.leftChar_eq_lam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:14.924025+00:00
-- url     : https://prove2.me/theorems/1cc85596-64c7-4866-b8f9-9508e61be812
-- title:
--   Parahoric Vec: left Char eq lam
-- statement:
--   The Parahoric Vec construction uses the left Char eq lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L73-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L73-L97

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ}
local notation "e₀" => stdSum (rfl : r + t = r + t)
local notation "E₀" => two (stdSum (rfl : r + t = r + t))

theorem GlobalTheory.ParahoricVec.leftChar_eq_lam (χ : kˣ →* ℂˣ) (hχ : IsTame χ) (p : parab k (two (stdSum (rfl : r + t = r + t))))
    (j : (lev r t χ hχ).J) (h : (p : GL (Fin (r + t)) k) = j) : leftChar r t χ p = (lev r t χ hχ).lam j := by sorry
