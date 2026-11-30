-- Prove2me | Theorems.hex_00.hex_d5.Thm_RMT_centeredMatrixBilinearNet_codomain_card_le_seventeen_pow
-- name    : RMT.centeredMatrixBilinearNet_codomain_card_le_seventeen_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:37.495865+00:00
-- url     : https://prove2.me/theorems/00d50e7f-d079-5413-939e-a4cc340ac99b
-- title:
--   RMT: centered Matrix Bilinear Net codomain card le seventeen pow
-- statement:
--   The RMT construction uses the centered Matrix Bilinear Net codomain card le seventeen pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L655-L661
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L655-L661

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

theorem RMT.centeredMatrixBilinearNet_codomain_card_le_seventeen_pow {m n : ℕ} (hm : 0 < m)
    (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN :
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m)))) :
    (N.codomainNet.card : ℝ) ≤ 17 ^ m := by sorry
