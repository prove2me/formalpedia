-- Prove2me | solution 2 for GlobalTheory.ArchMetric.restrict_gramDet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:39:09.610361+00:00
-- url     : https://prove2.me/submissions/557a26e5-f138-4cf1-892e-604ae1c2f53d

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
theorem solution (W : Submodule K V) (σ : K →+* ℂ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : ι → W) :
    (h.restrict W).gramDet σ e = h.gramDet σ fun i => (e i : V) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
