-- Prove2me | solution 1 for GlobalTheory.FGDepth.Coord.hs0
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T01:05:11.406491+00:00
-- url     : https://prove2.me/submissions/7f5a6b20-0869-4c5a-a4a4-5c383b72ca33

import Mathlib.RingTheory.MvPowerSeries.Substitution

open MvPowerSeries

theorem solution {C : Type} [Field C] {σ τ : Type} [Finite σ]
    {a : σ → MvPowerSeries τ C} (h : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a :=
  hasSubst_of_constantCoeff_zero h
