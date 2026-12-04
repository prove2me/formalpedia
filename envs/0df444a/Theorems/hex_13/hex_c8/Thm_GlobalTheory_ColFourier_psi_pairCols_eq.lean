-- Prove2me | Theorems.hex_13.hex_c8.Thm_GlobalTheory_ColFourier_psi_pairCols_eq
-- name    : GlobalTheory.ColFourier.psi_pairCols_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:59:28.562957+00:00
-- url     : https://prove2.me/theorems/13c8c59b-d7e1-588d-96b3-7140677750fe
-- title:
--   Col Fourier: psi pair Cols eq
-- statement:
--   The Col Fourier construction uses the psi pair Cols eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierEqFiniteFourierSumDepth.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierEqFiniteFourierSumDepth.lean#L43-L58

import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_93.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierEqFiniteFourierSumDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ColFourier
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A C : Type} [Fintype A] [DecidableEq C]

theorem GlobalTheory.ColFourier.psi_pairCols_eq {ψ : AddChar k Circle} (hψ : HasConductor ψ 1) {ϖ : kˣ} {n : ℕ} (P : Finset C)
    {Y : Matrix A C k} (hY : ∀ i, ∀ j ∈ P, ((ϖ ^ n : kˣ) : k) * Y i j ∈ 𝒪[k]) {U V : Matrix A P k}
    (h : ∀ i j, U i j - V i j ∈ cball (ϖ ^ n)) : ψ (pairCols P Y U) = ψ (pairCols P Y V) := by sorry
