-- Prove2me | Theorems.hex_19.hex_2e.Thm_GlobalTheory_UpperGrowth_qsum_diff
-- name    : GlobalTheory.UpperGrowth.qsum_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:29:56.294486+00:00
-- url     : https://prove2.me/theorems/192eef40-cf07-56db-9fb8-e905c6559e22
-- title:
--   Upper Growth: qsum diff
-- statement:
--   The Upper Growth construction uses the qsum diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L149-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L149-L154

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
open GlobalTheory GlobalTheory.UpperGrowth
open Complex

theorem GlobalTheory.UpperGrowth.qsum_diff {n d : ℕ} {D : Set (Fin n → ℂ)} (τ : (Fin n → ℂ) → Fin d → Fin d → ℂ)
    (hτ : DifferentiableOn ℂ τ D) (v : Fin d → ℝ) :
    DifferentiableOn ℂ (fun s => ∑ i, ∑ j, (v i : ℂ) * τ s i j * (v j : ℂ)) D := by sorry
