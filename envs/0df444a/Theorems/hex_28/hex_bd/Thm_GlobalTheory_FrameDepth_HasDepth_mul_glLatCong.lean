-- Prove2me | Theorems.hex_28.hex_bd.Thm_GlobalTheory_FrameDepth_HasDepth_mul_glLatCong
-- name    : GlobalTheory.FrameDepth.HasDepth.mul_glLatCong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:17:46.514976+00:00
-- url     : https://prove2.me/theorems/28bd18e4-cbef-5fe1-b396-c71556aba945
-- title:
--   Has Depth: mul gl Lat Cong
-- statement:
--   The Has Depth construction uses the mul gl Lat Cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemGlLatCongOfSmul.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemGlLatCongOfSmul.lean#L67-L75

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_cf.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OmAUnipFourierInv
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_88.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGlLatCongOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model ValuativeRel
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FrameDepth
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem GlobalTheory.FrameDepth.HasDepth.mul_glLatCong {A : Type*} {ϖ : kˣ} {e : ℕ} {Λ : Submodule 𝒪[k] (D → k)}
    {Ψ : Matrix A D k → ℂ} (h : HasDepth ϖ e Λ Ψ) {g : GL D k} (hg : g ∈ glLatCong (ϖ ^ e) Λ)
    (Y : Matrix A D k) : Ψ (Y * g.val) = Ψ Y := by sorry
