-- Prove2me | Theorems.hex_10.hex_fe.Thm_GlobalTheory_ArchMetric_ConjInvariant_gramDet_conjugate
-- name    : GlobalTheory.ArchMetric.ConjInvariant.gramDet_conjugate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:54:46.695622+00:00
-- url     : https://prove2.me/theorems/10feb96e-e792-5eed-9d83-0f5ec124a162
-- title:
--   Conj Invariant: gram Det conjugate
-- statement:
--   The Conj Invariant construction uses the gram Det conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSmulMemOfMemSpanLattice.lean#L322-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSmulMemOfMemSpanLattice.lean#L322-L327

import Mathlib
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSmulMemOfMemSpanLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix
open scoped ComplexOrder ComplexConjugate
open GlobalTheory
open GlobalTheory.ArchMetric
variable {K : Type*} [Field K] {V V' V'' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V'']
variable (h : ArchMetric K V)
variable (σ : K →+* ℂ) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {h}

theorem GlobalTheory.ArchMetric.ConjInvariant.gramDet_conjugate (hc : h.ConjInvariant) (e : ι → V) :
    h.gramDet (ComplexEmbedding.conjugate σ) e = h.gramDet σ e := by sorry
