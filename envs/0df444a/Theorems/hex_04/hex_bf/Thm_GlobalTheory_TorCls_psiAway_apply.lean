-- Prove2me | Theorems.hex_04.hex_bf.Thm_GlobalTheory_TorCls_psiAway_apply
-- name    : GlobalTheory.TorCls.psiAway_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:17:04.955223+00:00
-- url     : https://prove2.me/theorems/04bfc5a8-3d96-43ac-9e86-1d085c3516b2
-- title:
--   Tor Cls: psi Away apply
-- statement:
--   The Tor Cls construction uses the psi Away apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormGroupToPadicPointsDegreeOneEqUnitaryPoints.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormGroupToPadicPointsDegreeOneEqUnitaryPoints.lean#L26-L27

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TorCls
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorCls.psiAway_apply (G : HTGroup p) (x : (AfP p ⊗[ℚ] G.C)ˣ) (z : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ) :
    psiAway G x z = (x * z.1 * x⁻¹, z.2) := by sorry

attribute [defeq] GlobalTheory.TorCls.psiAway_apply
