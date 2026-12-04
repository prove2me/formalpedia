-- Prove2me | Theorems.hex_25.hex_89.Thm_GlobalTheory_LagrFormLine_lagCo_isotropic
-- name    : GlobalTheory.LagrFormLine.lagCo_isotropic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:48:12.070268+00:00
-- url     : https://prove2.me/theorems/258912be-9da9-50df-b665-e2668067a5c8
-- title:
--   Lagr Form Line: lag Co isotropic
-- statement:
--   The Lagr Form Line construction uses the lag Co isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagCoIsotropic.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagCoIsotropic.lean#L173-L176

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

theorem GlobalTheory.LagrFormLine.lagCo_isotropic (co : Darboux (symp c ξ JA JB) κ) {C : Matrix β ν E} (h : Cᵀ * JB * C.map c = 0) :
    ∀ a ∈ lagCo co C, ∀ b ∈ lagCo co C, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2 := by sorry
