-- Prove2me | Theorems.hex_19.hex_6e.Thm_GlobalTheory_SwapRule_isHW_map
-- name    : GlobalTheory.SwapRule.isHW_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:53:45.591486+00:00
-- url     : https://prove2.me/theorems/196e8e1b-7f3f-5de4-aa4e-114bab445b77
-- title:
--   Swap Rule: is HW map
-- statement:
--   The Swap Rule construction uses the is HW map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaRuleExchangePairMembers.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaRuleExchangePairMembers.lean#L92-L102

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembers
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}

theorem GlobalTheory.SwapRule.isHW_map {n m : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (act : Mat n m →ₗ[ℂ] Module.End ℂ V) (act' : Mat n m →ₗ[ℂ] Module.End ℂ W) (e : V →ₗ[ℂ] W)
    (he : Function.Injective e) (h : ∀ Z v, e (act Z v) = act' Z (e v)) (μ : Ix n m → ℚ) (v : V)
    (hv : IsHW act μ v) : IsHW act' μ (e v) := by sorry
