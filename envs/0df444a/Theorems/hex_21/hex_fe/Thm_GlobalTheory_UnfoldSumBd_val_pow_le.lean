-- Prove2me | Theorems.hex_21.hex_fe.Thm_GlobalTheory_UnfoldSumBd_val_pow_le
-- name    : GlobalTheory.UnfoldSumBd.val_pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:53:00.188089+00:00
-- url     : https://prove2.me/theorems/21fe7ff3-8289-546e-ba63-aa13adb1564d
-- title:
--   Unfold Sum Bd: val pow le
-- statement:
--   The Unfold Sum Bd construction uses the val pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralPositionOneEqFiniteSum.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralPositionOneEqFiniteSum.lean#L24-L27

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSum
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralPositionOneEqFiniteSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSumBd
open GlobalTheory.SymChain GlobalTheory.SymBridge GlobalTheory.UnfoldSum

theorem GlobalTheory.UnfoldSumBd.val_pow_le {k : Type} [Field k] [ValuativeRel k] (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1)
    {N B : ℕ} (h : N ≤ B) : valuation k ((ϖ : k) ^ B) ≤ valuation k ((ϖ : k) ^ N) := by sorry
