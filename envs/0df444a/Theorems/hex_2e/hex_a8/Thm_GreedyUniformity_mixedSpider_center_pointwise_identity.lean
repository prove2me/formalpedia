-- Prove2me | Theorems.hex_2e.hex_a8.Thm_GreedyUniformity_mixedSpider_center_pointwise_identity
-- name    : GreedyUniformity.mixedSpider_center_pointwise_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:04.172016+00:00
-- url     : https://prove2.me/theorems/2ea8f76f-b76e-4f52-ba05-1942815b278a
-- title:
--   Greedy Uniformity: mixed Spider center pointwise identity
-- statement:
--   Pointwise algebraic identity whose average, together with E[W]=0,
--   turns the centre deviation into a positive second-order term.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L97-L111
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L97-L111

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_center_pointwise_identity
    {k j : ℕ} (hj : j ≤ k) :
    1 / (mixedSpiderA k + mixedSpiderW k j) -
        1 / mixedSpiderA k =
      mixedSpiderW k j ^ 2 /
          (mixedSpiderA k ^ 2 *
            (mixedSpiderA k + mixedSpiderW k j)) -
        mixedSpiderW k j / mixedSpiderA k ^ 2 := by sorry
