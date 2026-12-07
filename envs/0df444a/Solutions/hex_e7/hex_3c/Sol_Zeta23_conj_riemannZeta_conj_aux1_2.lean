-- Prove2me | solution 2 for Zeta23_conj_riemannZeta_conj_aux1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:43.065535+00:00
-- url     : https://prove2.me/submissions/8fa1c315-ca05-48b4-ad29-e51aff1f47b8

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open scoped Complex ComplexConjugate
theorem solution (s : ℂ) (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
