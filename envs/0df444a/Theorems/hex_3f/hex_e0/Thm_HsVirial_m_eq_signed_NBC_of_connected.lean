-- Prove2me | Theorems.hex_3f.hex_e0.Thm_HsVirial_m_eq_signed_NBC_of_connected
-- name    : HsVirial.m_eq_signed_NBC_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:36.637647+00:00
-- url     : https://prove2.me/theorems/3fe0d2a0-a5c7-5d01-9810-d58cd24aaee1
-- title:
--   Hs Virial: m eq signed NBC of connected
-- statement:
--   The Hs Virial construction uses the m eq signed NBC of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L418-L477
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L418-L477

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.m_eq_signed_NBC_of_connected
    {G : SimpleGraph V} (hG : G.Connected) :
    m G = (-1 : Int) ^ (Fintype.card V - 1) * (NBC G : Int) := by sorry
