-- Prove2me | Theorems.hex_0e.hex_1e.Thm_GlobalTheory_SchurExt_SmoothPart_map_inv_of
-- name    : GlobalTheory.SchurExt.SmoothPart.map_inv_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:35:09.861693+00:00
-- url     : https://prove2.me/theorems/0e1ebb25-8190-53ac-aef5-8bc19f6c8800
-- title:
--   Smooth Part: map inv of
-- statement:
--   The Smooth Part construction uses the map inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L56-L59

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
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) {m r : ℕ}

theorem GlobalTheory.SchurExt.SmoothPart.map_inv_of {k : ℕ} (N : Matrix (Fin k) (Fin k) R) (h : IsUnit N.det) : N⁻¹.map p = (N.map p)⁻¹ := by sorry
