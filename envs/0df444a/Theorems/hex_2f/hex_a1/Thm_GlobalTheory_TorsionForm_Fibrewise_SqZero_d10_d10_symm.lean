-- Prove2me | Theorems.hex_2f.hex_a1.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d10_d10_symm
-- name    : GlobalTheory.TorsionForm.Fibrewise.SqZero.d10_d10_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:33:47.214303+00:00
-- url     : https://prove2.me/theorems/2fa13959-1dbb-42a8-b8cf-7db510f19575
-- title:
--   Sq Zero: d10 d10 symm
-- statement:
--   The Sq Zero construction uses the d10 d10 symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L60-L66

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise GlobalTheory.TorsionForm.Fibrewise.SqZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (ψ : E → ℂ) (b : E) (hψ : ContDiff ℝ 2 ψ)
include hψ

theorem GlobalTheory.TorsionForm.Fibrewise.SqZero.d10_d10_symm (x y : E) :
    d10 (fun b' => d10 ψ b' x) b y = d10 (fun b' => d10 ψ b' y) b x := by sorry
