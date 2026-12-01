-- Prove2me | Theorems.hex_1e.hex_e4.Thm_GreedyUniformity_binomialAverageQ_sub
-- name    : GreedyUniformity.binomialAverageQ_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:24.670499+00:00
-- url     : https://prove2.me/theorems/1ee401d7-609f-5648-8682-0ec1470a9338
-- title:
--   Greedy Uniformity: binomial Average Q sub
-- statement:
--   The Greedy Uniformity construction uses the binomial Average Q sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L63-L70
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L63-L70

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.binomialAverageQ_sub
    (k : ℕ) (f g : ℕ → ℚ) :
    binomialAverageQ k (fun j => f j - g j) =
      binomialAverageQ k f - binomialAverageQ k g := by sorry
