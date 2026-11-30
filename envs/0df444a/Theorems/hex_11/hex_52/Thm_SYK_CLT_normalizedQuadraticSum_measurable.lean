-- Prove2me | Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
-- name    : SYK.CLT.normalizedQuadraticSum_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:07.121224+00:00
-- url     : https://prove2.me/theorems/1152e84d-4b26-5cf2-9404-1b974e65659b
-- title:
--   CLT: normalized Quadratic Sum measurable
-- statement:
--   Measurability of the finite quadratic fluctuation on the coupling space.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L64-L67
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L64-L67

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.normalizedQuadraticSum_measurable (N q : ℕ) :
    Measurable (normalizedQuadraticSum N q) := by sorry
