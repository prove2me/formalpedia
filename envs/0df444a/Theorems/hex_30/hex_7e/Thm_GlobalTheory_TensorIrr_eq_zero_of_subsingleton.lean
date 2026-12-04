-- Prove2me | Theorems.hex_30.hex_7e.Thm_GlobalTheory_TensorIrr_eq_zero_of_subsingleton
-- name    : GlobalTheory.TensorIrr.eq_zero_of_subsingleton
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:57:15.938647+00:00
-- url     : https://prove2.me/theorems/307ed874-51a3-5078-8b22-c14e1eb9c8ae
-- title:
--   Tensor Irr: eq zero of subsingleton
-- statement:
--   The Tensor Irr construction uses the eq zero of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta.lean#L62-L66

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurAndTensorSubmodule
import Definitions.hex_09.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarOfComm
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TensorIrr
open GlobalTheory.Chain.IoLift
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, AddCommGroup (K i)] [∀ i, Module ℂ (K i)]

theorem GlobalTheory.TensorIrr.eq_zero_of_subsingleton (i : ι) [Subsingleton (K i)] (t : ⨂[ℂ] j, K j) : t = 0 := by sorry
