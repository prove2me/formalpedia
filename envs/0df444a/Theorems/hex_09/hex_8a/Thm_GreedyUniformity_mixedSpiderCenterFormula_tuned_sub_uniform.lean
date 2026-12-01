-- Prove2me | Theorems.hex_09.hex_8a.Thm_GreedyUniformity_mixedSpiderCenterFormula_tuned_sub_uniform
-- name    : GreedyUniformity.mixedSpiderCenterFormula_tuned_sub_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:35.484696+00:00
-- url     : https://prove2.me/theorems/098aa904-4564-5edb-b7eb-f96693c69c68
-- title:
--   Greedy Uniformity: mixed Spider Center Formula tuned sub uniform
-- statement:
--   The tuned centre deviation is exactly the first expectation in the frozen
--   Stage-3 identity.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L115-L161
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L115-L161

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderCenterFormula_tuned_sub_uniform
    {k : ℕ} (hk : 0 < k) :
    mixedSpiderCenterFormula k (mixedSpiderTunedL k) -
        mixedSpiderUniformMass k =
      binomialAverageQ k
        (fun j =>
          mixedSpiderW k j ^ 2 /
            (mixedSpiderA k ^ 2 *
              (mixedSpiderA k + mixedSpiderW k j))) := by sorry
