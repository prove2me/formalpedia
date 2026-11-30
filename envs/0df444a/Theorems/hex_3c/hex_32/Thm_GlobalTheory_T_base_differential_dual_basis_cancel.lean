-- Prove2me | Theorems.hex_3c.hex_32.Thm_GlobalTheory_T_base_differential_dual_basis_cancel
-- name    : GlobalTheory.T.base_differential_dual_basis_cancel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:17:17.047126+00:00
-- url     : https://prove2.me/theorems/3c320e5c-4a30-44b9-a7e4-b034d62c9e24
-- title:
--   T: base differential dual basis cancel
-- statement:
--   The T construction uses the base differential dual basis cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancelStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancelStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancelStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.base_differential_dual_basis_cancel : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (β : Fin n → E) (ψ : E → ℂ) (b : E) (w : Ext (n + n + g)), ContDiff ℝ 2 ψ → ∑ i, (dBase β (fun b' => d10 ψ b' (β i)) b (wedge (dt g i) w) + dBase β (fun b' => d01 ψ b' (β i)) b (wedge (dtb g i) w)) = 0 := by sorry
