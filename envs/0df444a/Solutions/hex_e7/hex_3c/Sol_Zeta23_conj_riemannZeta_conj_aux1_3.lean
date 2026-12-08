-- Prove2me | solution 3 for Zeta23_conj_riemannZeta_conj_aux1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:28.104489+00:00
-- url     : https://prove2.me/submissions/979ffd23-8238-48a0-94ff-0dbf03d410ff

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open scoped Complex ComplexConjugate
theorem solution (s : ℂ) (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
