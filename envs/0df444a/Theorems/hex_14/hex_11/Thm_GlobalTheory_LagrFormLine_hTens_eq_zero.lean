-- Prove2me | Theorems.hex_14.hex_11.Thm_GlobalTheory_LagrFormLine_hTens_eq_zero
-- name    : GlobalTheory.LagrFormLine.hTens_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:14.116537+00:00
-- url     : https://prove2.me/theorems/1411f4a9-2c0b-5363-8d37-609301b5b9ea
-- title:
--   Lagr Form Line: h Tens eq zero
-- statement:
--   The Lagr Form Line construction uses the h Tens eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagCoIsotropic.lean#L146-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagCoIsotropic.lean#L146-L161

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.LinPair
noncomputable section
open GlobalTheory GlobalTheory.LagrFormLine
open MeasureTheory ValuativeRel
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E}
  {α β ν κ : Type} [Fintype α] [Fintype β] [Fintype ν] [Fintype κ] {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E}

theorem GlobalTheory.LagrFormLine.hTens_eq_zero {C : Matrix β ν E} (h : Cᵀ * JB * C.map c = 0) (z z' : Matrix α ν E) :
    hTens c JA JB (z * Cᵀ) (z' * Cᵀ) = 0 := by sorry
