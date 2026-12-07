-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.SphericalHecke.diagonalGeneralLinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:14.399191+00:00
-- url     : https://prove2.me/submissions/665e69c8-ad30-452b-9330-4b708913fb8e

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped MatrixGroups Pointwise
universe u
open scoped LocalTopology
open MeasureTheory
theorem solution (R : Type u) [CommRing R] (d : ℕ)
    (u : Fin d → Units R) (i j : Fin d) :
    diagonalGeneralLinear R d u i j = if i = j then (u i : R) else 0 := by 
  rfl
