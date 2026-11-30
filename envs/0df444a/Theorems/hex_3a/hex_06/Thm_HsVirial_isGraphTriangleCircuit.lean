-- Prove2me | Theorems.hex_3a.hex_06.Thm_HsVirial_isGraphTriangleCircuit
-- name    : HsVirial.isGraphTriangleCircuit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:15.391288+00:00
-- url     : https://prove2.me/theorems/3a06c694-2e32-538a-86e6-110f02646ef4
-- title:
--   Hs Virial: is Graph Triangle Circuit
-- statement:
--   The Hs Virial construction uses the is Graph Triangle Circuit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L65-L122
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L65-L122

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.isGraphTriangleCircuit
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habG : s(a, b) ∈ G.edgeSet)
    (hacG : s(a, c) ∈ G.edgeSet)
    (hbcG : s(b, c) ∈ G.edgeSet) :
    IsGraphCircuit G {s(a, b), s(a, c), s(b, c)} := by sorry
