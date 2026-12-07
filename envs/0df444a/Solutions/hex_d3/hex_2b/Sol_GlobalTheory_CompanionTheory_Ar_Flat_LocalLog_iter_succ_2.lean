-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:49.23815+00:00
-- url     : https://prove2.me/submissions/cd54f449-52b6-48cf-a47e-6bc4dcb0a6ed

import Mathlib
import Definitions.hex_46.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IterDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocalLog
theorem solution {B V : Type} (h : B × V → V) (k : ℕ) (p : B × V) :
    iter h (k + 1) p = h (p.1, iter h k p) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
