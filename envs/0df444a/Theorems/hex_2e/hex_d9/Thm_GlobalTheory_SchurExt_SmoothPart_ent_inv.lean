-- Prove2me | Theorems.hex_2e.hex_d9.Thm_GlobalTheory_SchurExt_SmoothPart_ent_inv
-- name    : GlobalTheory.SchurExt.SmoothPart.ent_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:31:02.163635+00:00
-- url     : https://prove2.me/theorems/2ed9aa8a-1f0f-5a20-bc37-4ccf4b849539
-- title:
--   Smooth Part: ent inv
-- statement:
--   The Smooth Part construction uses the ent inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L32-L48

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

theorem GlobalTheory.SchurExt.SmoothPart.ent_inv {p : ℕ} {f : X → Matrix (Fin p) (Fin p) K} (hf : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) s)
    (hu : ∀ x ∈ s, IsUnit (f x).det) : ∀ i j, ContDiffOn ℝ ∞ (fun x => (f x)⁻¹ i j) s := by sorry
