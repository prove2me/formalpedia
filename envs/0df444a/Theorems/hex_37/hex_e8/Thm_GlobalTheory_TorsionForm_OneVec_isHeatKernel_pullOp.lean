-- Prove2me | Theorems.hex_37.hex_e8.Thm_GlobalTheory_TorsionForm_OneVec_isHeatKernel_pullOp
-- name    : GlobalTheory.TorsionForm.OneVec.isHeatKernel_pullOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:06.001136+00:00
-- url     : https://prove2.me/theorems/37e89200-088d-52c1-b6de-150e12345756
-- title:
--   One Vec: is Heat Kernel pull Op
-- statement:
--   The One Vec construction uses the is Heat Kernel pull Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPull.lean#L74-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPull.lean#L74-L157

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSectionsStatement
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVectorStatement
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentityStatement
import Definitions.hex_62.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomainStatement
import Definitions.hex_1a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPull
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
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open HeatPull

theorem GlobalTheory.TorsionForm.OneVec.isHeatKernel_pullOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ} (hD : IsDatum B τ M j h) (β : Fin n → E)
    (a : Fin n → ℂ) {b : E} (hb : b ∈ B) (u : ℝ) (D : Set (Fl g))
    (hDom : IsAddFundamentalDomain M D volume)
    (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g))
    (hK : IsHeatKernel τ M j h β b u D K) :
    IsHeatKernel τ M j h ![∑ i, a i • β i] b u D fun t z z' => pullOp a (K t z z') := by sorry
