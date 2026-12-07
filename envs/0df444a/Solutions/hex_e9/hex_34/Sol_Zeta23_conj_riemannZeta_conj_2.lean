-- Prove2me | solution 2 for Zeta23_conj_riemannZeta_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:38.783053+00:00
-- url     : https://prove2.me/submissions/fabc078e-ccff-4372-afe9-29b96b23b910

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open scoped Complex ComplexConjugate
theorem solution (s : ℂ) : conj (riemannZeta (conj s)) = riemannZeta s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
