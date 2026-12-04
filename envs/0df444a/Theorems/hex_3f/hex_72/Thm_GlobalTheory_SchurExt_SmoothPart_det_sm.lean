-- Prove2me | Theorems.hex_3f.hex_72.Thm_GlobalTheory_SchurExt_SmoothPart_det_sm
-- name    : GlobalTheory.SchurExt.SmoothPart.det_sm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:33:39.814507+00:00
-- url     : https://prove2.me/theorems/3f7290e2-020f-5e95-97b5-1012b656d08f
-- title:
--   Smooth Part: det sm
-- statement:
--   The Smooth Part construction uses the det sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L27-L30

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {K : Type} [NormedCommRing K] [NormedAlgebra ℝ K] [CompleteSpace K]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}

theorem GlobalTheory.SchurExt.SmoothPart.det_sm {p : ℕ} {f : X → Matrix (Fin p) (Fin p) K} (hf : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (f x).det) s := by sorry
