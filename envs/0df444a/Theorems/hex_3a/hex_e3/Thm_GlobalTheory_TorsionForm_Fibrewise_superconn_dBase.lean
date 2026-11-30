-- Prove2me | Theorems.hex_3a.hex_e3.Thm_GlobalTheory_TorsionForm_Fibrewise_superconn_dBase
-- name    : GlobalTheory.TorsionForm.Fibrewise.superconn_dBase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:46:19.145415+00:00
-- url     : https://prove2.me/theorems/3ae3f079-2bd7-5eff-a5a2-a74cce29f6c1
-- title:
--   Fibrewise: superconn d Base
-- statement:
--   The Fibrewise construction uses the superconn d Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFibreAgreement.lean#L98-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFibreAgreement.lean#L98-L135

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Definitions.hex_cf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibnizStatement
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommuteStatement
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancelStatement
import Definitions.hex_08.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVanishingLocalProductDecompositionStatement
import Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Fibrewise.superconn_dBase {B : Set E} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
    (β : Fin n → E) (u : ℝ) (ψ : E → ℂ) (r : Pt E g → Ext (n + n + g)) (P : Pt E g)
    (hψ : ContDiff ℝ ∞ ψ) (hr : DifferentiableAt ℝ r P) :
    superconn τ h β u (fun Q => dBase β ψ Q.1 (r Q)) P =
      -dBase β ψ P.1 (superconn τ h β u r P) +
        ∑ i, (dBase β (fun b' => d10 ψ b' (β i)) P.1 (wedge (dt g i) (r P)) +
          dBase β (fun b' => d01 ψ b' (β i)) P.1 (wedge (dtb g i) (r P))) := by sorry
