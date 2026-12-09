-- Prove2me | Theorems.hex_34.hex_be.Thm_GlobalTheory_PartialDetSmooth_partialDet_contDiffOn
-- name    : GlobalTheory.PartialDetSmooth.partialDet_contDiffOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:34:13.896096+00:00
-- url     : https://prove2.me/theorems/34be8823-084f-506e-b420-d3f50c5e9032
-- title:
--   Partial Det Smooth: partial Det cont Diff On
-- statement:
--   The Partial Det Smooth construction uses the partial Det cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFderivDet.lean#L33-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFderivDet.lean#L33-L53

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_76.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFderivDet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
open GlobalTheory GlobalTheory.PartialDetSmooth

theorem GlobalTheory.PartialDetSmooth.partialDet_contDiffOn : ∀ (d : ℕ) (N : Set ((Fin d → ℂ) × (Fin d → ℂ)))
    (G : (Fin d → ℂ) × (Fin d → ℂ) → Fin d → ℂ), IsOpen N → ContDiffOn ℝ ∞ G N →
    ContDiffOn ℝ ∞ (fun p : (Fin d → ℂ) × (Fin d → ℂ) =>
      (fderiv ℝ (fun ξ => G (p.1, ξ)) p.2).det) N := by sorry
