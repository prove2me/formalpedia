-- Prove2me | Theorems.hex_28.hex_8e.Thm_GlobalTheory_SchurNear_lowUni_map
-- name    : GlobalTheory.SchurNear.lowUni_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:31:20.167998+00:00
-- url     : https://prove2.me/theorems/288e385a-d4a5-5a72-bf34-3c83e229312e
-- title:
--   Schur Near: low Uni map
-- statement:
--   The Schur Near construction uses the low Uni map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall.lean#L113-L116

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_0f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt Filter
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SchurNear
variable {E : Type} [Field E] [NumberField E] {α : Type}
variable {R T : Type} [CommRing R] [CommRing T] {m r : ℕ}

theorem GlobalTheory.SchurNear.lowUni_map (p : R →+* T) (Y : Matrix (Fin (r + 1)) (Fin (m + 1)) R) :
    (lowUni Y).map p = lowUni (Y.map p) := by sorry
