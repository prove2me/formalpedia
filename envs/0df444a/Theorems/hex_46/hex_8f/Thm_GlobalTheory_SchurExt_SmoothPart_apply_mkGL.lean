-- Prove2me | Theorems.hex_46.hex_8f.Thm_GlobalTheory_SchurExt_SmoothPart_apply_mkGL
-- name    : GlobalTheory.SchurExt.SmoothPart.apply_mkGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:31:05.305895+00:00
-- url     : https://prove2.me/theorems/468fae65-67a3-5576-8fa0-32077f913c14
-- title:
--   Smooth Part: apply mk GL
-- statement:
--   The Smooth Part construction uses the apply mk GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L111-L114

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SchurExt.SmoothPart.apply_mkGL {k : ℕ} (φ : GA E k → ℂ) (N : Matrix (Fin k) (Fin k) (Ad E)) (h : IsUnit N.det) :
    φ (mkGL N) = chart φ (finGL E k (mkGL (N.map (pFin E)))) (toL (N.map (pInf E))) := by sorry
