-- Prove2me | Theorems.hex_1f.hex_e6.Thm_GreedyUniformity_binomialAverageQ_const
-- name    : GreedyUniformity.binomialAverageQ_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:24.625501+00:00
-- url     : https://prove2.me/theorems/1fe6701b-1ef8-5865-8536-3e101476bae6
-- title:
--   Greedy Uniformity: binomial Average Q const
-- statement:
--   The Greedy Uniformity construction uses the binomial Average Q const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L43-L52
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L43-L52

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.binomialAverageQ_const (k : ℕ) (c : ℚ) :
    binomialAverageQ k (fun _ => c) = c := by sorry
