-- Prove2me | Theorems.hex_29.hex_63.Thm_LiCriterion_nhdsWithin_neBot_punctured
-- name    : LiCriterion.nhdsWithin_neBot_punctured
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:51.142418+00:00
-- url     : https://prove2.me/theorems/29635ace-9347-5790-b893-08096ab88d0b
-- title:
--   Li Criterion: nhds Within ne Bot punctured
-- statement:
--   The Li Criterion construction uses the nhds Within ne Bot punctured property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L24-L42
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L24-L42

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion

theorem LiCriterion.nhdsWithin_neBot_punctured (z0 : ℂ) : NeBot (𝓝[≠] z0) := by sorry
