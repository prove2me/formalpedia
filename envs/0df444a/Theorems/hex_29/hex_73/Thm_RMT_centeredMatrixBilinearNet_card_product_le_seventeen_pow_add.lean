-- Prove2me | Theorems.hex_29.hex_73.Thm_RMT_centeredMatrixBilinearNet_card_product_le_seventeen_pow_add
-- name    : RMT.centeredMatrixBilinearNet_card_product_le_seventeen_pow_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:06.529125+00:00
-- url     : https://prove2.me/theorems/29736931-3442-549d-86b2-133ae93d3562
-- title:
--   RMT: centered Matrix Bilinear Net card product le seventeen pow add
-- statement:
--   The RMT construction uses the centered Matrix Bilinear Net card product le seventeen pow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L664-L685
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L664-L685

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.centeredMatrixBilinearNet_card_product_le_seventeen_pow_add {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))))
    (hN_codomain :
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m)))) :
    (((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ)) ≤ 17 ^ (m + n) := by sorry
